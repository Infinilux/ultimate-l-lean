import UltimateL_WoodinGHUnionGood

/-! A total enumeration of well-founded relations. Ill-founded codes are sent to the empty relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


include real ad dc th in
set_option maxHeartbeats 3200000 in
theorem gh_union_clean (pr : M.IsCartesianProduct J W κ κ) (py : M.IsPowerSetOf Y W)
    (gf : M.IsSetFunctionFromTo J G R κ) (go : M.IsSetSurjectiveOnto J G R κ)
    (hf : M.IsSetFunctionFromTo J H R Y) (ho : M.IsSetSurjectiveOnto J H R Y)
    (pc : GhUnionTriple Z w R θ (GhUnionRel (M:=M) G H)) :
    ∃ C, M.IsSetFunctionFromTo J C R Y ∧ (∀ p P, Rd_entry_d p P C → Wf_rel_d κ P) ∧
      (∀ P, M.MemberSubset P W → Wf_rel_d κ P → ∃ p, M.mem p R ∧ Rd_entry_d p P C) ∧
      GhUnionTriple Z w R θ (GhUnionRel (M:=M) G C) := by
  obtainₛ (point) C,cf,read := ⟪p ∈ R ↦ Q ∈ Y | ∀ t, t ∈ Q ↔
    ∃ P, rd_entry0_sat_l(p,P,H) ∧ t ∈ P ∧ Wf_rel_d(κ,P)⟫ using J
  case value =>
    intro p rp
    obtain ⟨P,py',pp⟩ := hf.2.2 _ rp
    obtainₛ Q,q := ⟪t ∈ P | Wf_rel_d(κ,P)⟫
    have law t : M.mem t Q ↔ ∃ D, Rd_entry_d p D H ∧ M.mem t D ∧ Wf_rel_d κ D := by
      rw [q]
      refine ⟨fun ⟨tp,wf⟩ => ⟨P,pp,tp,wf⟩,?_⟩
      rintro ⟨D,pd,td,wf⟩
      obtain rfl := hf.1.2 _ _ _ pp pd
      exact ⟨td,wf⟩
    exact ⟨Q,(py _).mpr (fun t tq => (py _).mp py' _ ((q _).mp tq).1),law,fun S eq =>
      Z.1.eq_of_same_members _ _ (fun t => (law t).trans (eq t).symm)⟩
  have key {p Q P} (pq : Rd_entry_d p Q C) (pp : Rd_entry_d p P H) (t) :
      M.mem t Q ↔ M.mem t P ∧ Wf_rel_d κ P := by
    rw [((read _ _).mp pq).2 t]
    refine ⟨?_,fun ⟨tp,wf⟩ => ⟨P,pp,tp,wf⟩⟩
    rintro ⟨D,pd,td,wf⟩
    obtain rfl := hf.1.2 _ _ _ pp pd
    exact ⟨td,wf⟩
  refine ⟨C,cf,?_,?_,?_⟩
  · intro p Q pq
    obtain ⟨P,_,pp⟩ := hf.2.2 _ (cf.input_mem_of_pairMember pq)
    by_cases wf : Wf_rel_d κ P
    · have eq := Z.1.eq_of_same_members Q P fun t =>
        (key pq pp t).trans ⟨And.left,fun tp => ⟨tp,wf⟩⟩
      exact eq.symm ▸ wf
    intro A _ ne
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,?_⟩
    rintro b _ ⟨t,_,tq⟩
    exact wf ((key pq pp _).mp tq).2
  · intro P sub wf
    obtain ⟨p,rp,pp⟩ := ho P ((py _).mpr sub)
    obtain ⟨Q,_,pq⟩ := cf.2.2 _ rp
    have eq := Z.1.eq_of_same_members Q P fun t =>
      (key pq pp t).trans ⟨And.left,fun tp => ⟨tp,wf⟩⟩
    exact ⟨p,rp,eq ▸ pq⟩
  intro a b c na nb nc
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th (pc na nb nc)
    (gh_union_good_pc Z real ad dc th @pc na))
  intro x xf
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  obtain ⟨P,_,pp⟩ := hf.2.2 _ (rr (na.2.2 _ xf))
  obtain ⟨Q,_,pq⟩ := cf.2.2 _ (rr (na.2.2 _ xf))
  obtain ⟨i,_,bi⟩ := gf.2.2 _ (rr (nb.2.2 _ xf))
  obtain ⟨j,_,cj⟩ := gf.2.2 _ (rr (nc.2.2 _ xf))
  rw [gh_union_good_iff Z pr py gf go hf ho pp,gh_union_rel_iff Z gf hf pp bi cj,
    gh_union_rel_iff Z gf cf pq bi cj]
  constructor
  · rintro ⟨⟨t,ij,tp⟩,wf⟩
    exact ⟨t,ij,(key pq pp _).mpr ⟨tp,wf⟩⟩
  rintro ⟨t,ij,tq⟩
  obtain ⟨tp,wf⟩ := (key pq pp _).mp tq
  exact ⟨⟨t,ij,tp⟩,wf⟩

#print axioms gh_union_clean
end UltimateL.Intro.RankMarker
