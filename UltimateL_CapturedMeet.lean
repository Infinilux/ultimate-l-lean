import UltimateL_TraceFinite

/-!
# Claim 2.15.2: the common extension of two captured tower conditions

The common condition is formed by separation *in the collapsed model*.
Its seed is the union of the two old seeds. For every internal closure
test, this union is a closed point in the image. Elementarity reflects
existence of a closed point, hence stationarity. This proves directedness
inside G rather than just compatibility in the underlying forcing.
-/

namespace UltimateL.CollapseTrace

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {j : M.Domain → N.Domain}
  (e : Pe_d (M := M) (N := N) j)
  (m : M.Models KP) (n : N.Models KP)

section Tests
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- A single closure test has a witness in c. -/
set_predicate ClosedHit_d / closedHit_m (ω F c) in M using I :=
  ⟪∃ a ∈ c, Fs_closed_d(ω, F, a)⟫

end Tests

include e in
theorem closed_hit_iff (ω F c : M.Domain) :
    ClosedHit_d (kp_pair_l m) ω F c ↔ ClosedHit_d (kp_pair_l n) (j ω) (j F) (j c) := by
  let ρ : Env M 3 := ⟨fun i => [ω,F,c].get i, fun _ => F⟩
  exact (closedHit_sat_l (kp_pair_l m) m.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
    ((e _ (by simp -implicitDefEqProofs) ρ).trans
      (closedHit_sat_l (kp_pair_l n) n.1 (image_env_l j ρ) .newest (.bound 1) (.bound 2)))

include e in
theorem inhabited_of_image {c : M.Domain} {t : N.Domain} (ht : N.mem t (j c)) :
    ∃ z, M.mem z c := by
  let ρ : Env M 1 := ⟨fun _ => c, fun _ => c⟩
  let φ : Formula 1 1 := .existsE (.mem .newest (.bound 1))
  have h : Formula.satisfies (image_env_l j ρ) φ :=
    (Formula.satisfies_exists_iff _ _).mpr
      ⟨t, (Formula.satisfies_mem_iff _ .newest (.bound 1)).mpr ht⟩
  obtain ⟨z, hz⟩ := (Formula.satisfies_exists_iff _ _).mp
    ((e φ (by simp [φ, Definitional.Formula.FreeClosed]) ρ).mpr h)
  exact ⟨z, (Formula.satisfies_mem_iff _ .newest (.bound 1)).mp hz⟩

include e n in
/-- A captured point yields stationarity; the test F need not have
any closure properties other than being a function on the finite tuples. -/
theorem stationary_of_seed {ω Z S c : M.Domain} {t : N.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (space : Fseq_space_d (kp_pair_l m) ω Z S)
    (bounded : ∀ z, M.mem z c → M.MemberSubset z Z)
    (ht : N.mem t (j c)) (seed : ∀ x, N.mem x t ↔ image M N j Z x) :
    Fs_stationary_d (kp_pair_l m) ω Z S c := by
  refine ⟨space, bounded, inhabited_of_image e ht, ?_⟩
  intro F hF
  exact (closed_hit_iff e m n ω F c).mpr ⟨t, ht, image_closed e m n hw std hF seed⟩

/-- The countable branch needs no extra conjunct here: a point is a
union of two countable traces, proved below. -/
set_predicate PairMeet_d / pairMeet_m (X Y Z a b c) in M :=
  ⟪∀ z, z ∈ c ↔ z ⊆ Z ∧ (∃ u ∈ a, Sp_inter_d(X, z, u)) ∧
    ∃ v ∈ b, Sp_inter_d(Y, z, v)⟫

theorem pair_meet_exists (zf : M.Models ZF) (X Y Z a b : M.Domain) :
    ∃ c, PairMeet_d (M := M) X Y Z a b c := by
  obtain ⟨Q, power⟩ := ZF.exists_powerSet zf Z
  obtainₛ c, read := ⟪z ∈ Q | (∃ u ∈ a, Sp_inter_d(X, z, u)) ∧
      ∃ v ∈ b, Sp_inter_d(Y, z, v)⟫
  exact ⟨c, fun z => (read z).trans (and_congr (power z) Iff.rfl)⟩

include e in
theorem pair_meet_map {X Y Z a b c : M.Domain} (h : PairMeet_d (M := M) X Y Z a b c) :
    PairMeet_d (M := N) (j X) (j Y) (j Z) (j a) (j b) (j c) := by
  let ρ : Env M 6 := ⟨fun i => [X,Y,Z,a,b,c].get i, fun _ => a⟩
  exact (pairMeet_sat_l (image_env_l j ρ) .newest (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5)).mp
    ((e (pairMeet_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5))
      (by simp -implicitDefEqProofs) ρ).mp
      ((pairMeet_sat_l ρ .newest (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5)).mpr h))

include e in
theorem image_restrict {X Z : M.Domain} {u t : N.Domain} (sub : M.MemberSubset X Z)
    (hu : ∀ x, N.mem x u ↔ image M N j X x)
    (ht : ∀ x, N.mem x t ↔ image M N j Z x) :
    Sp_inter_d (M := N) (j X) t u := by
  intro x
  rw [hu x, ht x]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, sub w hw, rfl⟩, (mem_iff e w X).mp hw⟩
  · rintro ⟨⟨w, _, rfl⟩, hw⟩
    exact ⟨w, (mem_iff e w X).mpr hw, rfl⟩

include e n in
theorem pair_meet_seed {X Y Z a b c : M.Domain}
    (join : M.IsUnionOfTwo Z X Y)
    (pair : PairMeet_d (M := M) X Y Z a b c)
    (ha : towerMember N (j a) (image M N j X))
    (hb : towerMember N (j b) (image M N j Y)) :
    towerMember N (j c) (image M N j Z) := by
  obtain ⟨u, hu, su⟩ := ha
  obtain ⟨v, hv, sv⟩ := hb
  obtain ⟨t, ht⟩ := KP.exists_unionOfTwo n u v
  have seed (x) : N.mem x t ↔ image M N j Z x := by
    rw [ht x, su x, sv x]
    constructor
    · rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
      · exact ⟨w, (join w).mpr (Or.inl hw), he⟩
      · exact ⟨w, (join w).mpr (Or.inr hw), he⟩
    · rintro ⟨w, hw, he⟩
      exact ((join w).mp hw).elim (fun h => Or.inl ⟨w, h, he⟩) (fun h => Or.inr ⟨w, h, he⟩)
  refine ⟨t, (pair_meet_map e pair t).mpr ⟨?_, ⟨u, hu, ?_⟩, v, hv, ?_⟩, seed⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := (seed x).mp hx
    exact (mem_iff e w Z).mp hw
  · exact image_restrict e (fun x h => (join x).mpr (Or.inl h)) su seed
  · exact image_restrict e (fun x h => (join x).mpr (Or.inr h)) sv seed

section Tower
variable (zf : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP zf)

include e n in
theorem induced_directed {ω δ V P a b : M.Domain}
    (hw : M.IsOmega ω) (std : Acc N.mem (j ω))
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P ∨ Ct_carrier_d I ω V P)
    (ha : Induced M N j P a) (hb : Induced M N j P b) :
    ∃ c, Induced M N j P c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain ⟨ap, X, ua, sa⟩ := ha
  obtain ⟨bp, Y, ub, sb⟩ := hb
  have refines : Ft_refines_d I ω V P :=
    carrier.elim (fun h => h.refines_l I) (fun h => h.refines_l I)
  have ca := refines.valid a ap
  have cb := refines.valid b bp
  obtain ⟨Z, join⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) X Y
  have xz : M.MemberSubset X Z := fun x hx => (join x).mpr (Or.inl hx)
  have yz : M.MemberSubset Y Z := fun x hx => (join x).mpr (Or.inr hx)
  obtain ⟨c, pair⟩ := pair_meet_exists zf X Y Z a b
  obtain ⟨t, ht, seed⟩ := pair_meet_seed e n join pair sa sb
  obtain ⟨S, space⟩ := ZF.fseq_space_exists_l I zf hw Z
  have stationary := stationary_of_seed e (ZF.modelsKP zf) n hw std space
    (fun z hz => ((pair z).mp hz).1) ht seed
  have uc := stationary.union_l I zf hw
  have hx := ft_support_rank_l I zf rank ca.1 ua
  have hy := ft_support_rank_l I zf rank cb.1 ub
  obtain ⟨U, hU, xu, yu⟩ := v_joint_bound_l I rank hx hy
  have hz := v_subset_mem_l I rank hU (fun x h => ((join x).mp h).elim (xu x) (yu x))
  obtain ⟨Q, hQ⟩ := ZF.exists_powerSet zf Z
  have hc : M.mem c V := v_subset_mem_l I rank (v_power_mem_l I rank limit hz hQ)
    (fun z h => (hQ z).mpr ((pair z).mp h).1)
  have full : Ft_cond_d I ω V c := ⟨hc, Z, S, uc, stationary⟩
  have cp : M.mem c P := by
    rcases carrier with f | q
    · exact (f c).mpr full
    · refine (q c).mpr ⟨full, ?_⟩
      intro z h
      obtain ⟨sub, ⟨u, hu, zu⟩, v, hv, zv⟩ := (pair z).mp h
      have zz : Sp_inter_d (M := M) Z z z := fun x =>
        ⟨fun h' => ⟨h', sub x h'⟩, And.left⟩
      exact ct_trace_countable_l I zf hw join zz zu zv
        (((q a).mp ap).2 u hu) (((q b).mp bp).2 v hv)
  exact ⟨c, ⟨cp, Z, uc, t, ht, seed⟩,
    ⟨Z, X, uc, ua, xz, fun z h => ((pair z).mp h).2.1⟩,
    ⟨Z, Y, uc, ub, yz, fun z h => ((pair z).mp h).2.2⟩⟩

end Tower
end UltimateL.CollapseTrace
