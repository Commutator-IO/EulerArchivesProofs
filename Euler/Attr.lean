/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public meta import Lean

/-!
# Source attribute: where a declaration comes from in Euler's works

`@[euler "E26, 105"]` records, on a declaration, the place in Leonhard Euler's works that it
formalises, as `"E<n>, pages"`: the work by its Eneström number, as the Euler Archive cites it,
then a page or a range of pages of the original printing. It is modelled on the `montpellier` and
`quillen` attributes of GrothendieckArchivesProofs and QuillenArchivesProofs, themselves modelled
on Stacks' `@[stacks]`.

It is a pure annotation: it stores the declaration's name and the string in the environment
extension `sourceExt` and does nothing else. It changes no docstring, adds no constant and has no
effect on elaboration or on the axioms of the declaration.

## Main definitions

* `Euler.Source.sourceExt`: the record of which declaration comes from which page;
* `Euler.Source.allEntries`: every entry visible in an environment;
* `#source_tags?`: lists the entries added in the current file.
-/

@[expose] public section

meta section

open Lean Elab Command

namespace Euler.Source

/-- A recorded source: `ref` is the string of the attribute, e.g. `"E26, 105"`. -/
structure Entry where
  /-- The declaration carrying the attribute. -/
  declName : Name
  /-- `"E<n>, pages"`. -/
  ref : String
  deriving BEq, Hashable, Inhabited, Repr

/-- The environment extension recording every source attribute. -/
initialize sourceExt : SimplePersistentEnvExtension Entry (Array (Array Entry)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries
    addEntryFn := fun entries _ => entries
  }

/-- Every entry visible in `env`, imported ones included. -/
def allEntries (env : Environment) : Array Entry :=
  let state := PersistentEnvExtension.getState sourceExt env
  state.2.flatten ++ state.1.toArray.reverse

/-- Check a reference: `E` and an Eneström number, a comma, a page. -/
def checkRef (ref : String) : Except String Unit := do
  let parts := ref.splitOn ", "
  unless parts.length ≥ 2 && parts.all (!·.isEmpty) do
    throw s!"expected \"E<n>, pages\", e.g. \"E26, 105\", got \"{ref}\""
  let e := parts.headD ""
  unless e.front == 'E' && e.length ≥ 2 && (e.drop 1).all Char.isDigit do
    throw s!"\"{e}\" is not an Eneström number such as E26"

/-- Check and record the entry. -/
def addEntry (decl : Name) (ref : String) : CoreM Unit := do
  match checkRef ref with
  | .ok () => pure ()
  | .error e => throwError e
  if (allEntries (← getEnv)).any fun e => e.declName == decl && e.ref == ref then
    logWarning m!"'{decl}' already carries this source; skipping duplicate."
  else
    modifyEnv (sourceExt.addEntry · { declName := decl, ref })

/-- `@[euler "E26, 105"]`: the declaration comes from Euler's work E26, page 105 of its original
printing. -/
syntax (name := eulerAttr) "euler " str : attr

initialize
  registerBuiltinAttribute {
    name := `eulerAttr
    descr := "Record the place in Euler's works that this declaration formalises."
    add := fun decl stx _ => do
      let ref ← match stx with
        | `(attr| euler $r) => pure r.getString
        | _ => throwUnsupportedSyntax
      addEntry decl ref
  }

/-- List the source attributes added in the current file. -/
elab "#source_tags?" : command => do
  let entries := (PersistentEnvExtension.getState sourceExt (← getEnv)).1.reverse
  let lines := entries.map fun e => m!"{e.ref}: {e.declName}"
  logInfo (MessageData.joinSep lines "\n")

end Euler.Source
