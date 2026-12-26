import UltimateL_WoodinWilsonCombinedBudget
import UltimateL_WoodinWeakCollapseTrees
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.Model.Forcing.Truth.Isomorphism

/-! # Residual probes after the fixed first generic

The combined-product estimate gives a forcing assertion on the literal
product, not on an unspecified forcing-equivalent two-step presentation.
Reconstruct the product from the **given** first filter and each generic
for the checked second factor. Thus the original pair covers every real
of every such probe; nothing says that these reals were already present.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {P R Q S B D p : M.Domain} (prod : Prod_d Z P R Q S B D)
    (O : Cond_order_d M P R P) (U : Cond_order_d M Q S Q)
    (OP : Cond_order_d M B D B)
    (top : ∀ x, M.mem x P → Entry_d M x p R)
    {H : M.Domain → Prop} (h : Generic_d M P R P H) (hp : H p)
local_alias "A" => extension_l M Z P R P H
local_alias "ZA" => preserves_zf_l O Z h
variable (j : FullMap M A) (ground : ∀ x, Gval_d M P R P H x (j.map x))
    (count : ∃ en : Nat → M.Domain, Function.Surjective en)

include O h ground count prod U OP top hp in
/-- Fixed-product analogue of iteration transfer. The exact set of
product conditions is an input; a bound proved for those very conditions
therefore suffices. No generic for the second coordinate is an input. -/
theorem checked_product_residual {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (a : Fin n → M.Domain) (cov : ForcesChecked B D φ a) :
    ForcesChecked (j.map Q) (j.map S) φ (fun i => j.map (a i)) := by
  let OQ := image_cond_order_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full U
  obtain ⟨enum,onto⟩ := count
  obtain ⟨enum',onto'⟩ := extension_countable_l (B := P) (R := R) (z := P) (G := H) Z enum onto
  have ck a₀ t (ht : Check_d M p a₀ t) : Qval_d M P R P H t (j.map a₀) := by
    obtain ⟨y,hy⟩ := name_value_l (R := R) (z := P) (U := H)
      (check_name_l M (check_range_l M Z) (h.proper p hp).1 ht)
    exact ((ground a₀).unique_l O Z h ⟨p,t,hp,ht,hy⟩).symm ▸ hy
  intro b hb ne
  obtain ⟨τ,hτ⟩ := Classical.axiomOfChoice (fun i : Fin n =>
    (zf_check_l A ZA hb (j.map (a i))).imp fun _ ht => ht.1)
  have names i := check_name_l A (check_range_l A ZA) hb (hτ i)
  refine ⟨τ,hτ,forces_countable_l OQ ZA enum' onto' φ closed
    ⟨τ,fun _ => b⟩ names hb ne ?_⟩
  intro K kG kb η vals
  obtain ⟨k,kc,_,_⟩ := check_map_l OQ ZA kG kb
  have kg x := (gval_check_map_l OQ ZA kG kb k kc x (k x)).mpr rfl
  obtain ⟨pg,iso⟩ := prod.extension_l Z O U OP top h hp j.map ck
    (fun _ _ _ _ => Iff.rfl) OQ kG
  obtain ⟨c,hc⟩ := pg.inhabited
  obtain ⟨l,lc,_,_⟩ := check_map_l OP Z pg hc
  have lg x := (gval_check_map_l OP Z pg hc l lc x (l x)).mpr rfl
  have transfer := iso.formula_l l (fun x => k (j.map x)) lg (fun x => kg (j.map x))
    (fun _ _ _ v v' => v.unique_l OQ ZA kG v') φ a p
  have same i : k (j.map (a i)) = η.bound i := qval_unique_l (kc _ _ (hτ i)) (vals i)
  exact (Formula.closed_env_l φ closed (funext same)).mp
    (transfer.mp (checked_truth Z OP pg closed cov l lg p))

include O h ground count prod U OP top hp in
/-- In the fixed tail extension this is an actual forcing assertion for
the remaining checked probe (not an existentially selected probe generic).
The tree pair is the checked image of the pair covered by the product. -/
theorem wilson_residual_probe_cover {w Y F T S₀ : M.Domain}
    (cover : Cr_force_cover_d (M := M) B D w Y F T S₀) :
    Cr_force_cover_d (M := A) (j.map Q) (j.map S) (j.map w) (j.map Y)
      (j.map F) (j.map T) (j.map S₀) := by
  have tr := checked_product_residual Z prod O U OP top h hp j ground count
    cr_tree_total_m cr_tree_total_m_freeClosed (fun i => [w,Y,F,T,S₀].get i) cover
  have args : (fun i : Fin 5 => j.map ([w,Y,F,T,S₀].get i)) =
      (fun i : Fin 5 => [j.map w,j.map Y,j.map F,j.map T,j.map S₀].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))))
  rw [args] at tr
  exact tr

#print axioms checked_product_residual
#print axioms wilson_residual_probe_cover

include O h ground count prod U OP top hp in
/-- The remaining probe need not be a ground poset: a product bound for
the canonical κ-collapse yields coverage for every poset of size at most
κ in the actual first extension. The first forcing is strictly smaller
than κ so that its checked κ is still an uncountable cardinal. -/
theorem wilson_residual_probe_cover_bounded (C : M.Models ZFC)
    {w κ μ Ω Y F T S₀ : M.Domain} (hw : M.IsOmega w)
    (card : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) w κ)
    (mk : M.mem μ κ) (sm : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P μ)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w κ Q)
    (ord : ∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ M.MemberSubset y x)
    (alphabet : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Y w Ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Y F)
    (pos : Tree_d F T) (neg : Tree_d F S₀)
    (cover : Cr_force_cover_d (M := M) B D w Y F T S₀)
    {V W : A.Domain} (ordV : Cond_order_d A V W V)
    (small : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) V (j.map κ)) :
    Cr_force_cover_d (M := A) V W (j.map w) (j.map Y) (j.map F) (j.map T) (j.map S₀) := by
  let CA := preserves_zfc_l O C h
  have wA := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZA) hw
  obtain ⟨k,kc,_,_⟩ := check_map_l O Z h hp
  have checks x t (ck : Check_d M p x t) : Qval_d M P R P H t (j.map x) :=
    (gval_check_map_l O Z h hp k kc x (j.map x)).mp (ground x) ▸ kc x t ck
  have cardA := small_cardinal_l O C h hw card.2 mk sm hp j.map j.inj j.full checks card.1
  have unc : A.IsUncountableCardinal (kp_pair_l (ZF.modelsKP ZA)) (j.map w) (j.map κ) :=
    ⟨cardA,j.mem.mpr card.2⟩
  have entry := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZA.1
  have ordA (s t : A.Domain) : Entry_d A s t (j.map S) ↔
      A.mem s (j.map Q) ∧ A.mem t (j.map Q) ∧ A.MemberSubset t s := by
    constructor
    · intro st
      obtain ⟨s,t,old,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full st
      obtain ⟨hs,ht,sub⟩ := (ord s t).mp old
      exact ⟨j.mem.mpr hs,j.mem.mpr ht,(image_subset_iff_l j.map j.inj j.full).mpr sub⟩
    · rintro ⟨hs,ht,sub⟩
      obtain ⟨s,hs₀,rfl⟩ := (j.full Q s).mp hs
      obtain ⟨t,ht₀,rfl⟩ := (j.full Q t).mp ht
      exact (entry s t S).mp ((ord s t).mpr ⟨hs₀,ht₀,(image_subset_iff_l j.map j.inj j.full).mp sub⟩)
  obtain ⟨enum,onto⟩ := count
  have countA := extension_countable_l (B := P) (R := R) (z := P) (G := H) Z enum onto
  exact force_cover_of_collapse CA countA ordV wA unc small
    (image_fseq_l Z ZA j.map j.inj j.full hw wA fs)
    (image_cond_order_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full U) ordA
    (image_product_l j.map j.inj j.full alphabet) (image_fseq_l Z ZA j.map j.inj j.full hw wA words)
    (image_tree_l j.map j.inj j.full pos) (image_tree_l j.map j.inj j.full neg)
    (wilson_residual_probe_cover Z prod O U OP top h hp j ground ⟨enum,onto⟩ cover)

#print axioms wilson_residual_probe_cover_bounded

end UltimateL.Intro.WeakCollapse
