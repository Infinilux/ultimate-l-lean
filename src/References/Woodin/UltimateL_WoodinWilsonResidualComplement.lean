import UltimateL_WoodinWilsonResidualProbe
import UltimateL_CommonOuter

/-! # Both signs for arbitrary new small posets

The first extension can add reals, so the checked old real set is
not asserted to be the entire new positive projection. Instead the
common-branch rank rules out overlap even after the probe; combine
that rank with the residual all-reals covering assertion. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v

private theorem force_complement_from_older_pair
    {M : Structure.{u}} {N : Structure.{v}} (C : M.Models ZFC) (CN : N.Models ZFC)
    (e : FullMap M N) {w R X H Y F T S : M.Domain}
    (pair : GroundPair (ZFC.models_zf_l C) w R X H Y F T S)
    (count : ∃ enum : Nat → N.Domain, Function.Surjective enum)
    {P U : N.Domain} (O : Cond_order_d N P U P)
    (cover : Cr_force_cover_d (M := N) P U (e.map w) (e.map Y) (e.map F) (e.map T) (e.map S)) :
    ForcesChecked P U complement_m (fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i) := by
  let ZN := ZFC.models_zf_l CN
  let row : Fin 5 → N.Domain := fun i => [e.map w,e.map Y,e.map F,e.map T,e.map S].get i
  obtain ⟨reals,alphabet,words,pos,neg,old⟩ := pair
  intro p hp _
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l N ZN hp (row i)).imp fun _ h => h.1)
  have names i := check_name_l N (check_range_l N ZN) hp (ck i)
  refine ⟨τ,ck,forces_countable CN O count complement_m complement_m_freeClosed τ names hp ?_⟩
  intro G g gp η vals
  let ZE := preserves_zf_l O ZN g
  obtain ⟨l,lc,lf,li⟩ := check_map_l O ZN g gp
  let k : FullMap N (extension_l N ZN P U P G) := ⟨l,li,lf⟩
  have lg x := (gval_check_map_l O ZN g gp l lc x (l x)).mpr rfl
  have total := cover.truth_l CN O g l lg
  let map := e.composed k
  have disj := disjoint_in_outer C ZE map.map map.inj map.full reals.1 alphabet words pos neg old
  have same i : η.bound i = l (row i) := qval_unique_l (vals i) (lc _ _ (ck i))
  have eq : η.bound = fun i => [l (e.map w),l (e.map Y),l (e.map F),l (e.map T),l (e.map S)].get i :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
  apply (complement_sat_l ZE η).mpr
  change Complement ZE η.bound
  rw [eq]
  intro x fx
  exact ⟨disj x,fun ns => (total x fx).resolve_right ns⟩

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P R Q S B D p : M.Domain} (prod : Prod_d Z P R Q S B D)
    (O : Cond_order_d M P R P) (U : Cond_order_d M Q S Q) (OP : Cond_order_d M B D B)
    (top : ∀ x, M.mem x P → Entry_d M x p R) {H : M.Domain → Prop} (h : Generic_d M P R P H) (hp : H p)
local_alias "A" => extension_l M Z P R P H
local_alias "ZA" => preserves_zf_l O Z h
variable (j : FullMap M A) (ground : ∀ x, Gval_d M P R P H x (j.map x))
    (count : ∃ en : Nat → M.Domain, Function.Surjective en)

include O h ground count prod U OP top hp in
/-- The tree pair checked into the fixed first extension forces literal
complementarity for every (possibly new) poset of size ≤ κ there. There
is no assumption that the first or second extension adds no reals. -/
theorem wilson_residual_probe_complement_bounded
    {w κ μ Ω Y F T S₀ R₀ X : M.Domain}
    (pair : GroundPair Z w R₀ X Ω Y F T S₀)
    (card : M.IsUncountableCardinal I w κ) (mk : M.mem μ κ) (sm : M.CardinalLessOrEqual I P μ)
    (fs : Fseq_space_d I w κ Q)
    (ord : ∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ M.MemberSubset y x)
    (cover : Cr_force_cover_d (M := M) B D w Y F T S₀)
    {V W : A.Domain} (ordV : Cond_order_d A V W V)
    (small : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) V (j.map κ)) :
    ForcesChecked V W complement_m (fun i => [j.map w,j.map Y,j.map F,j.map T,j.map S₀].get i) := by
  obtain ⟨real,alphabet,words,pos,neg,old⟩ := pair
  have cov := wilson_residual_probe_cover_bounded Z prod O U OP top h hp j ground count C real.1
    card mk sm fs ord alphabet words pos neg cover ordV small
  obtain ⟨en,onto⟩ := count
  exact force_complement_from_older_pair C (preserves_zfc_l O C h) j
    ⟨real,alphabet,words,pos,neg,old⟩ (extension_countable_l (B := P) (R := R) (z := P) (G := H) Z en onto)
    ordV cov

#print axioms wilson_residual_probe_complement_bounded
include O h ground count prod U OP top hp in
/-- The exact pair may live in the native inner model. No equality of its
checked real set with the set of prefactor (or upper) reals is needed. -/
theorem wilson_residual_probe_complement_from_inner
    {N : Structure.{v}} (CN : N.Models ZFC) (r : FullMap N M)
    {w Y F T S₀ R₀ X Ω : N.Domain} {κ μ : M.Domain}
    (pair : GroundPair (ZFC.models_zf_l CN) w R₀ X Ω Y F T S₀)
    (card : M.IsUncountableCardinal I (r.map w) κ) (mk : M.mem μ κ)
    (sm : M.CardinalLessOrEqual I P μ)
    (fs : Fseq_space_d I (r.map w) κ Q)
    (ord : ∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ M.MemberSubset y x)
    (cover : Cr_force_cover_d (M := M) B D (r.map w) (r.map Y) (r.map F) (r.map T) (r.map S₀))
    {V W : A.Domain} (ordV : Cond_order_d A V W V)
    (small : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) V (j.map κ)) :
    ForcesChecked V W complement_m (fun i =>
      [j.map (r.map w),j.map (r.map Y),j.map (r.map F),j.map (r.map T),j.map (r.map S₀)].get i) := by
  let ZN := ZFC.models_zf_l CN
  have wM := image_omega_kp_l r.map r.inj r.full ZN (ZF.modelsKP Z) pair.1.1
  have data := pair
  obtain ⟨_,alphabet,words,pos,neg,_⟩ := data
  have cov := wilson_residual_probe_cover_bounded Z prod O U OP top h hp j ground count C wM
    card mk sm fs ord (image_product_l r.map r.inj r.full alphabet)
    (image_fseq_l ZN Z r.map r.inj r.full pair.1.1 wM words)
    (image_tree_l r.map r.inj r.full pos) (image_tree_l r.map r.inj r.full neg) cover ordV small
  obtain ⟨en,onto⟩ := count
  exact force_complement_from_older_pair CN (preserves_zfc_l O C h) (r.composed j) pair
    (extension_countable_l (B := P) (R := R) (z := P) (G := H) Z en onto) ordV cov

#print axioms wilson_residual_probe_complement_from_inner

end UltimateL.Intro.WeakCollapse
