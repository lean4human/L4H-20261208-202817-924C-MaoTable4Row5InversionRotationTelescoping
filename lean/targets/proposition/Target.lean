import Mathlib

/-- Write cycles with their maxima first, sort by those maxima and erase parentheses. -/
def MaoRowFive.canonicalWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    List (Fin (n + 1)) :=
  let maxima := Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x
  (maxima.sort (· ≤ ·)).flatMap fun x => if p x = x then [x] else p.toList x

/-- Read the canonical word as a permutation. -/
noncomputable def MaoRowFive.foata {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  Function.invFun (fun w : Equiv.Perm (Fin (n + 1)) => List.ofFn fun i => w i)
    (MaoRowFive.canonicalWord p)

/-- Apply Foata, invert the word as a permutation, decode, then rotate. -/
noncomputable def MaoRowFive.inversionRotation {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  let decoded := Function.invFun (@MaoRowFive.foata n) (MaoRowFive.foata p).symm
  (Fin.revPerm.trans decoded).trans Fin.revPerm

/-- Integer-valued fixed-point indicator. Paper labels are Lean indices plus one. -/
def MaoRowFive.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Table 4, row 5, with the first fixed-point indicator as the telescoping function. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoRowFive.fix p 0 - MaoRowFive.fix p (Fin.last n) =
      MaoRowFive.fix p 0 - MaoRowFive.fix (MaoRowFive.inversionRotation p) 0
