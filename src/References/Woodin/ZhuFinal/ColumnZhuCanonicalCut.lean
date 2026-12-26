import UBStrongCodeOrdinalSystem
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

/-- Exact local Hartogs cut, independent of the choice of a stronger code. -/
noncomputable def VpCanonicalCutValue (S d a : M.Domain) : Prop :=
  ∃ T, ∃ seed : Seed (M:=M) S d T,
    ∃ y : (relativeModel Z T).Domain,y.val=a ∧
      VpHartogsCut (la_model_zf_l T Z seed.transitive) ⟨d,seed.contains_right Z⟩ y

theorem vp_canonical_cut_value_sat_l {n : Nat} (ρ : Env M n) (s d a : Term n) :
    Formula.satisfies ρ (vp_rel_cut_m s d a) ↔
      VpCanonicalCutValue Z (s.eval ρ) (d.eval ρ) (a.eval ρ) := by
  obtain ⟨T,seed⟩ := seed_exists Z (s.eval ρ) (d.eval ρ)
  exact ⟨fun h => ⟨T,seed,(vp_rel_cut_read Z ρ s d a seed).mp h⟩,
    fun ⟨_,seed,h⟩ => (vp_rel_cut_read Z ρ s d a seed).mpr h⟩

@[simp] theorem vp_rel_cut_m_freeClosed {n : Nat} (s d a : Term n)
    (sc : s.freeSupport=[]) (dc : d.freeSupport=[]) (ac : a.freeSupport=[]) :
    (vp_rel_cut_m s d a).FreeClosed := vp_rel_cut_closed s d a sc dc ac

set_predicate_rule vpCutCanonicalRule := vp_canonical_cut_value_sat_l

include Z in
theorem vp_canonical_cut_value_unique {S d a b : M.Domain}
    (ha : VpCanonicalCutValue Z S d a) (hb : VpCanonicalCutValue Z S d b) : a=b := by
  let ρ : Env M 4 := ⟨fun i => [S,d,a,b].get i,fun _=>S⟩
  obtain ⟨T,seed⟩ := seed_exists Z S d
  have sa := (vp_canonical_cut_value_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2)).mpr ha
  have sb := (vp_canonical_cut_value_sat_l Z ρ (.bound 0) (.bound 1) (.bound 3)).mpr hb
  obtain ⟨x,xa,hx⟩ := (vp_rel_cut_read Z ρ (.bound 0) (.bound 1) (.bound 2) seed).mp sa
  obtain ⟨y,yb,hy⟩ := (vp_rel_cut_read Z ρ (.bound 0) (.bound 1) (.bound 3) seed).mp sb
  exact xa.symm.trans ((congrArg (fun x : (relativeModel Z T).Domain=>x.val)
    (vp_hartogs_cut_unique (la_model_zf_l T Z seed.transitive) hx hy)).trans yb)

include Z in
theorem vp_canonical_cut_graph {S D B F : M.Domain} (g : VpCutGraph Z S D B F) :
    ∀ d,M.mem d D → ∀ a,Rd_entry_d d a F ↔ VpCanonicalCutValue Z S d a := by
  intro d dd a
  constructor
  · intro da
    obtain ⟨T,seed⟩ := seed_exists Z S d
    exact ⟨T,seed,g.2 d a da T seed⟩
  · intro h
    obtain ⟨b,_,db⟩ := g.1.2.2 d dd
    obtain ⟨T,seed⟩ := seed_exists Z S d
    exact vp_canonical_cut_value_unique Z ⟨T,seed,g.2 d b db T seed⟩ h ▸ db

set_predicate VpCanonicalCut / vpCanonicalCut_m (R S D U B F V X Q L δ f) in M using Z,Z.1,J :=
  ⟪RelDegreeSpace(R,S,D) ∧ RelMartin(R,S,D,U) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,D,B) ∧
    (∀ a,a ∈ B ↔ ∃ d ∈ D,rd_entry0_sat_l(d,a,F)) ∧
    (∀ d ∈ D,∀ a,rd_entry0_sat_l(d,a,F) ↔ vp_canonical_cut_value_sat_l(S,d,a)) ∧
    (∀ v,v ∈ V ↔ ∃ a ∈ B,v ∈ a) ∧ RelSectionSet(D,F,V,X) ∧ RelQuotient(U,X,Q) ∧
    (∀ q r,rd_entry0_sat_l(q,r,L) ↔ q ∈ Q ∧ r ∈ Q ∧ RelClassLt(U,q,r)) ∧
    Formula.satisfies_isSetCodedWellOrder_iff(L,Q) ∧
    Formula.satisfies_isWellOrderCollapseFunction_iff(f,L,Q,Q) ∧ Formula.satisfies_isRange_iff(δ,f)⟫

#print axioms vp_canonical_cut_value_unique
#print axioms vp_canonical_cut_graph
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

