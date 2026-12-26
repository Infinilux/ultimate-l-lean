import UltimateL_WoodinGHSteelBipartiteUnion
import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.Card.PowerBound

/-! Collect enough alphabets for an actual set of ordinal-coded
posets. Neither a class choice of trees nor a common bound on their
ranks is an input. The resulting single pair works for every poset
of size strictly below the cutoff (bounded by an ordinal below it). -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def SteelSmallOrdinalProbes (w R L A : M.Domain) : Prop :=
  ∀ {P U ν : M.Domain}, M.mem ν L → M.MemberSubset P ν → (∃ p, M.mem p P) →
    Cond_order_d M P U P →
    ∃ Γ Q F T S, GroundPair Z w R A Γ Q F T S ∧ Cr_force_cover_d (M:=M) P U w Q F T S

private set_predicate SteelAlphabetCollected / steelAlphabetCollected_m (w R L A i Γ) in M using Z, Z.1, I :=
  ⟪∀ P U, kpair0_sat_l(i,P,U) → (∃ ν ∈ L, P ⊆ ν) →
    (∃ p ∈ P, p = p) → cond_order_sat_l(P,U,P) →
      ∃ Q F T S, groundPair_sat_l(w,R,A,Γ,Q,F,T,S) ∧ cr_force_cover_sat_l(P,U,w,Q,F,T,S)⟫

include C in
theorem steel_collect_small_pair_alphabets {w R L A Λ : M.Domain}
    (oL : M.IsOrdinal L)
    (src : SteelSmallOrdinalProbes C w R L A) :
    ∃ D, ∀ {P U ν : M.Domain}, M.mem ν L → M.MemberSubset P ν → M.MemberSubset U Λ →
      (∃ p, M.mem p P) → Cond_order_d M P U P →
      ∃ Γ Q F T S, M.MemberSubset Γ D ∧ GroundPair Z w R A Γ Q F T S ∧
        Cr_force_cover_d (M:=M) P U w Q F T S := by
  classical
  obtainₛ X,xp := ⟪𝒫(L)⟫
  obtainₛ Y,yp := ⟪𝒫(Λ)⟫
  obtainₛ IDX,ip := ⟪X × Y⟫ using I
  let φ : BinarySchema 4 := ⟨Definitional.ClosedFormula.of_open
    (steelAlphabetCollected_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)
    (steelAlphabetCollected_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)⟩
  let ρ : Env M 4 := ⟨fun i => [w,R,L,A].get i,fun _ => w⟩
  have sound i Γ : φ.denote ρ i Γ ↔ SteelAlphabetCollected C w R L A i Γ := by
    simp only [φ, schema_read, steelAlphabetCollected_sat_l C] <;> rfl
  obtain ⟨family,each⟩ := ZF.collection_exists_d Z φ ρ IDX (fun i h => by
    obtain ⟨P,px,U,uy,d⟩ := (ip i).mp h
    by_cases ok : (∃ ν, M.mem ν L ∧ M.MemberSubset P ν) ∧ (∃ p, M.mem p P) ∧ Cond_order_d M P U P
    · obtain ⟨⟨ν,νL,pν⟩,pos,O⟩ := ok
      obtain ⟨Γ,Q,F,T,S,old,cov⟩ := src νL pν pos O
      refine ⟨Γ,(sound _ _).mpr (fun p u code _ _ _ => ?_)⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code d
      exact ⟨Q,F,T,S,old,cov⟩
    · refine ⟨w,(sound _ _).mpr (fun p u code hν ne O => ?_)⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code d
      exact (ok ⟨hν,ne.imp fun _ h => h.1,O⟩).elim)
  obtainₛ D,du := ⟪⋃family⟫
  refine ⟨D,fun {P U ν} νL pν uΛ pos O => ?_⟩
  obtain ⟨i,pi⟩ := I.total P U
  have pX := (xp P).mpr (fun x hx => oL.transitive ν νL x (pν x hx))
  obtain ⟨Γ,gf,row⟩ := each i ((ip i).mpr ⟨P,pX,U,(yp U).mpr uΛ,pi⟩)
  obtain ⟨Q,F,T,S,old,cov⟩ :=
    (sound i Γ).mp row P U pi ⟨ν,νL,pν⟩ (pos.imp fun _ h => ⟨h,fun _ => Iff.rfl⟩) O
  exact ⟨Γ,Q,F,T,S,fun x hx => (du x).mpr ⟨Γ,gf,hx⟩,old,cov⟩

include C in
/-- A single literal positive/negative pair, on one ordinal alphabet,
complements in every small forcing extension. The input pairs may
depend on the poset, not merely on its size. -/
theorem steel_one_pair_for_all_small_probes {w R L A : M.Domain}
    (hw : M.IsOmega w) (oL : M.IsOrdinal L) (wL : M.mem w L)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (probes : SteelSmallOrdinalProbes C w R L A) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      ∀ {P U ν : M.Domain}, M.mem ν L → M.CardinalLessOrEqual I P ν → Cond_order_d M P U P →
        Cr_force_cover_d (M:=M) P U w Y F T S := by
  obtainₛ Λ,lp := ⟪L × L⟫ using I
  obtain ⟨D,collect⟩ := steel_collect_small_pair_alphabets C (Λ:=Λ) oL probes
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtainₛ P,pp := ⟪{z}⟫
  obtain ⟨r,kr⟩ := I.total z z
  obtainₛ U,uu := ⟪{r}⟫
  have edge x y : Entry_d M x y U ↔ x = z ∧ y = z := by
    constructor
    · rintro ⟨t,kt,tu⟩
      exact kpair_injective_l M ((uu t).mp tu ▸ kt) kr
    · rintro ⟨rfl,rfl⟩
      exact ⟨r,kr,(uu r).mpr rfl⟩
  have O : Cond_order_d M P U P := by
    refine ⟨fun x hx => (edge x x).mpr ⟨(pp x).mp hx,(pp x).mp hx⟩,?_,?_⟩
    · intro x y v hx hy hv xy yv
      exact (edge x v).mpr ⟨(pp x).mp hx,(pp v).mp hv⟩
    · intro x hx xp
      exact False.elim (hz z (((edge x P).mp xp).2 ▸ (pp z).mpr rfl))
  have zL := oL.transitive w wL z zw
  obtain ⟨Γ,Q,F,T,S,sub,base,_⟩ := collect wL
    (fun x xp => (pp x).mp xp ▸ zw)
    (fun t tu => (lp t).mpr ⟨z,zL,z,zL,((uu t).mp tu).symm ▸ kr⟩)
    ⟨z,(pp z).mpr rfl⟩ O
  exact steel_uniform_limit_pair_of_bounded_alphabets C count oL lp base sub collect

#print axioms steel_collect_small_pair_alphabets
#print axioms steel_one_pair_for_all_small_probes
include C in
/-- This is the exact absolute-complementation interface used by the
repository's HomStarWitness definition, not a statement about weak
measure pools or a pair chosen after seeing the generic. -/
theorem steel_limit_absolute_complements {w R L A : M.Domain}
    (hw : M.IsOmega w) (oL : M.IsOrdinal L) (wL : M.mem w L)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (probes : SteelSmallOrdinalProbes C w R L A) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      ∀ P U, M.CardinalLess I P L → Cond_order_d M P U P →
        QComplements (M:=M) P U w Y F T S := by
  obtain ⟨H,Y,F,T,S,ho,base,all⟩ := steel_one_pair_for_all_small_probes C hw oL wL count probes
  refine ⟨H,Y,F,T,S,ho,base,fun P U small O => ?_⟩
  obtain ⟨ν,νL,pν⟩ := ZF.ordinal_small_bound_l I Z oL small
  exact (qComplements_iff P U w Y F T S).mpr (force_complement C O base (all νL pν O))

#print axioms steel_limit_absolute_complements
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
