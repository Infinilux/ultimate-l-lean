import UltimateL_WoodinGHLarsonCompareCircuitImage

/-! Truth of the two old columns inside the comparison circuit.
This is induction over the old internal WF graph, not an assumption
of evaluation absoluteness for arbitrary reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhLarsonCmpTruth / ghLarsonCmpTruth_m (V k a b) in M using Z, I :=
  ⟪∃ p ∈ V, GhLarsonCmpAddress(k,a,b,p)⟫

theorem gh_larson_cmp_truth_at {V k a b p : M.Domain} (code : GhLarsonCmpAddress Z k a b p) :
    GhLarsonCmpTruth Z V k a b ↔ M.mem p V := by
  refine ⟨?_,fun h => ⟨p,h,code⟩⟩
  rintro ⟨q,qv,qc⟩
  exact gh_larson_cmp_address_unique Z qc code ▸ qv

set_predicate GhLarsonCmpCopyDiff / ghLarsonCmpCopyDiff_m (V V' k s a) in M using Z, I :=
  ⟪¬ (GhLarsonCmpTruth(V',k,s,a) ↔ a ∈ V)⟫

set_option maxHeartbeats 4500000 in
theorem gh_larson_cmp_copy_truth
    {t : Env M 8} {w B δ Words Q T H₀ H₁ L F₀ F₁ X H L' F' G F s x V V' : M.Domain}
    (bo : M.IsOrdinal B) (od : M.IsOrdinal δ)
    (tagB : ∀ i, M.mem (t.bound i) B) (inj : Function.Injective t.bound)
    (sd : M.mem s δ)
    (g : GhLarsonCmpCircuit Z t w B δ Words Q H₀ H₁ L F₀ F₁ X H L' F')
    (side : (s=t.bound 0 ∧ G=H₀ ∧ F=F₀) ∨ (s=t.bound 1 ∧ G=H₁ ∧ F=F₁))
    (sub : M.MemberSubset T δ) (wf : Wf_rel_d T G)
    (edgeType : ∀ a b, Rd_entry_d a b G → M.mem a T ∧ M.mem b T)
    (wordType : ∀ a u, Rd_entry_d a u F → M.mem u Words)
    (ev : Bsem_d I T G L F x V) (ev' : Bsem_d I X H L' F' x V') :
    ∀ a, M.mem a T → (GhLarsonCmpTruth Z V' (t.bound 0) s a ↔ M.mem a V) := by
  have teq i j : t.bound i=t.bound j ↔ i=j := ⟨fun h => inj h,congrArg t.bound⟩
  have wireAt (k a b d : M.Domain) :
      GhLarsonCmpWire (M:=M) t w δ H₀ H₁ Q k a b (t.bound 0) s d ↔
        k=t.bound 0 ∧ a=s ∧ Rd_entry_d b d G := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [GhLarsonCmpWire,GhLarsonCmpEq,teq]
  have labelAt (a u : M.Domain) :
      GhLarsonCmpLabel (M:=M) t F₀ F₁ (t.bound 0) s a u ↔ Rd_entry_d a u F := by
    rcases side with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp [GhLarsonCmpLabel,GhLarsonCmpEq,teq]
  let t₀ := t.bound 0
  obtainₛ D,dd := ⟪a ∈ T | GhLarsonCmpCopyDiff(V,V',t₀,s,a)⟫
  intro a at'
  apply Classical.byContradiction
  intro fail
  obtain ⟨a₀,ad,amin⟩ := wf D (fun a da => ((dd a).mp da).1) ⟨a,(dd a).mpr ⟨at',fail⟩⟩
  obtain ⟨a₀t,bad⟩ := (dd a₀).mp ad
  obtain ⟨p,code⟩ := gh_larson_cmp_address_exists Z (bo.mem (tagB 0)) (od.mem sd) (od.mem (sub a₀ a₀t))
  have pX := (g.grid p).mpr ⟨t.bound 0,tagB 0,s,sd,a₀,sub a₀ a₀t,code⟩
  have below b (bt : M.mem b T) (ba : Rd_entry_d b a₀ G) :
      GhLarsonCmpTruth Z V' (t.bound 0) s b ↔ M.mem b V := by
    apply Classical.byContradiction
    intro f
    exact amin b ((dd b).mpr ⟨bt,f⟩) ba
  have neg : M.mem p L' ↔ M.mem a₀ L := by
    refine (g.negativeAt Z (tagB 0) sd (sub a₀ a₀t) code).trans ?_
    simp [GhLarsonCmpNegative,GhLarsonCmpEq,teq]
  have labels u : Rd_entry_d p u F' ↔ Rd_entry_d a₀ u F :=
    (g.labelAt Z (tagB 0) sd (sub a₀ a₀t) code).trans
      ⟨fun h => (labelAt a₀ u).mp h.2,fun h => ⟨wordType _ _ h,(labelAt a₀ u).mpr h⟩⟩
  have children :
      (∃ q, M.mem q X ∧ Rd_entry_d q p H ∧ M.mem q V') ↔
        ∃ b, M.mem b T ∧ Rd_entry_d b a₀ G ∧ M.mem b V := by
    constructor
    · rintro ⟨q,_,qp,qv⟩
      obtain ⟨k,kb,a,aa,b,bd,l,lb,c,cd,d,dd,qab,pcd,wire⟩ := (g.edges q p).mp qp
      obtain ⟨rfl,rfl,rfl⟩ := gh_larson_cmp_address_inj Z code pcd
      obtain ⟨rfl,rfl,ba⟩ := (wireAt k a b a₀).mp wire
      have bt := (edgeType b a₀ ba).1
      exact ⟨b,bt,ba,(below b bt ba).mp ⟨q,qv,qab⟩⟩
    · rintro ⟨b,bt,ba,bv⟩
      obtain ⟨q,qv,qab⟩ := (below b bt ba).mpr bv
      exact ⟨q,(g.grid q).mpr ⟨t.bound 0,tagB 0,s,sd,b,sub b bt,qab⟩,
        (g.edgeAt Z (tagB 0) sd (sub b bt) (tagB 0) sd (sub a₀ a₀t) qab code).mpr
          ((wireAt (t.bound 0) s b a₀).mpr ⟨rfl,rfl,ba⟩),qv⟩
  have lab : Blit_d I F' x p ↔ Blit_d I F x a₀ :=
    exists_congr fun u => and_congr (labels u) Iff.rfl
  have noLab : (¬ ∃ u, M.PairMember I p u F') ↔ ¬ ∃ u, M.PairMember I a₀ u F :=
    not_congr (exists_congr labels)
  exact bad ((gh_larson_cmp_truth_at Z code).trans ((bsem_node_l I ev' pX).trans
    ((or_congr lab (or_congr (and_congr neg (not_congr children))
      (and_congr (and_congr (not_congr neg) noLab) children))).trans (bsem_node_l I ev a₀t).symm)))

#print axioms gh_larson_cmp_copy_truth
end UltimateL.Intro.RankMarker
