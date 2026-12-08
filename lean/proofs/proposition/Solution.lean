-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive

open D5.S3.Combinatorics.FundamentalBijection

private theorem mao_row_five_foata_eq (n : ℕ) :
    @MaoRowFive.foata n = @MaoFoatic.foataForward n := by
  let oneLine : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1)) :=
    fun w => List.ofFn fun i => w i
  have hinj : Function.Injective oneLine := by
    intro w v h
    apply Equiv.ext
    intro i
    exact congrFun (List.ofFn_injective h : (fun j => w j) = (fun j => v j)) i
  funext p
  have hcanonical : MaoRowFive.canonicalWord p = MaoFoatic.canonicalWord p := by
    unfold MaoRowFive.canonicalWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [show (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) by
      ext x
      simp [MaoFoatic.IsCycleMax]]
    rfl
  have hword : oneLine (MaoFoatic.foataForward p) = MaoRowFive.canonicalWord p := by
    rw [hcanonical]
    change List.ofFn (fun i => MaoFoatic.foataForward p i) = MaoFoatic.canonicalWord p
    apply List.ext_getElem
    · simp [MaoFoatic.length_canonicalWord]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  change Function.invFun oneLine (MaoRowFive.canonicalWord p) = MaoFoatic.foataForward p
  rw [← hword, Function.leftInverse_invFun hinj]

theorem MaoRowFive.inversionRotation_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoRowFive.inversionRotation p = MaoFoaticRowFive.inversionRotation p := by
  unfold MaoRowFive.inversionRotation
  rw [mao_row_five_foata_eq n]
  let word := (MaoFoatic.foataForward p).symm
  have hinj : Function.Injective (@MaoFoatic.foataForward n) :=
    (@MaoFoatic.foata n).injective
  have hdecode : Function.invFun (@MaoFoatic.foataForward n) word =
      MaoFoatic.foataInverse word := by
    conv_lhs => rw [← MaoFoatic.foataForward_foataInverse word]
    exact Function.leftInverse_invFun hinj (MaoFoatic.foataInverse word)
  change ((Fin.revPerm.trans (Function.invFun (@MaoFoatic.foataForward n) word)).trans
    Fin.revPerm) = MaoFoaticRowFive.inversionRotation p
  rw [hdecode]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [MaoRowFive.inversionRotation_eq]
  exact MaoFoaticRowFive.table4_row5 p
