import UltimateL_WoodinGHWoodinCountablePreservation
import YesMetaZFC.SetTheory.InnerModel.OD.Minimum

/-! The uniform least-witness step in Koellner–Woodin 6.16:
for a countably complete OD(p) ultrafilter, adding its index as a
parameter gives no new subsets of a fixed internally countable
ordinal on a measure-one set. This does not assert that an arbitrary
index is a degree or that the measure is a cone measure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000

set_predicate GhWoodinNewSubset / ghWoodinNewSubset_m (p q α A) in M using K, Z.1, J :=
  ⟪A ⊆ α ∧ ha_sat_l[false] (q,A) ∧ ¬ ha_sat_l[false] (p,A)⟫

set_predicate GhWoodinLeastNew / ghWoodinLeastNew_m (p i α A) in M using Z, K, Z.1, J :=
  ⟪∃ q k, kpair0_sat_l(q,p,i) ∧ Ob_eval_d(k,q,A) ∧ GhWoodinNewSubset(p,q,α,A) ∧
    ∀ l ∈ k, ¬ ∃ B, Ob_eval_d(l,q,B) ∧ GhWoodinNewSubset(p,q,α,B)⟫

include Z in
theorem gh_woodin_least_new_exists {p i α q A : M.Domain}
    (pair : KPair_d M q p i) (new : GhWoodinNewSubset p q α A) :
    ∃ B, GhWoodinLeastNew Z p i α B := by
  obtain ⟨k,desc⟩ := (ob_code_l J Z).mp (oa_bracket_l.mp (ha_oa_l new.2.1))
  have ko : M.IsOrdinal k := desc.elim fun _ h => od_eval_ordinal_l J Z h.1
  let φ : UnarySchema 3 := ⟨closedₛ .existsE (.conj
    (ob_eval_m (.bound 1) (.bound 3) .newest)
    (ghWoodinNewSubset_m (.bound 2) (.bound 3) (.bound 4) .newest))⟩
  let ρ : Env M 3 := ⟨fun n => [p,q,α].get n,fun _ => p⟩
  have law l : φ.denote ρ l ↔ ∃ B, Ob_eval_d J l q B ∧ GhWoodinNewSubset p q α B := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      ob_eval_sat_l J Z.1,ghWoodinNewSubset_sat_l Z]
    rfl
  obtain ⟨l,_,yes,min⟩ := ZF.ordinal_min_l Z φ ρ ko ((law k).mpr ⟨A,desc,new⟩)
  obtain ⟨B,lb,nb⟩ := (law l).mp yes
  exact ⟨B,q,l,pair,lb,nb,fun m ml h => min m ml ((law m).mpr h)⟩

include Z in
theorem gh_woodin_least_new_unique {p i α A B : M.Domain}
    (a : GhWoodinLeastNew Z p i α A) (b : GhWoodinLeastNew Z p i α B) : A=B := by
  obtain ⟨q,k,pair,ka,na,amin⟩ := a
  obtain ⟨r,l,pair',lb,nb,bmin⟩ := b
  obtain rfl := J.unique pair pair'
  have ko : M.IsOrdinal k := ka.elim fun _ h => od_eval_ordinal_l J Z h.1
  have lo : M.IsOrdinal l := lb.elim fun _ h => od_eval_ordinal_l J Z h.1
  rcases KP.ordinal_trichotomy_l K ko lo with eq|kl|lk
  · exact ob_eval_unique_l J Z (eq ▸ ka) lb
  · exact (bmin k kl ⟨A,ka,na⟩).elim
  · exact (amin l lk ⟨B,lb,nb⟩).elim

set_predicate GhWoodinNewRelation / ghWoodinNewRelation_m (p D α Q) in M using Z,K,Z.1,J :=
  ⟪Formula.satisfies_isRelation_iff(Q) ∧ ∀ i ξ, rd_entry0_sat_l(i,ξ,Q) ↔
    i ∈ D ∧ ξ ∈ α ∧ ∃ A, GhWoodinLeastNew(p,i,α,A) ∧ ξ ∈ A⟫

include Z in
theorem gh_woodin_new_relation {p D α : M.Domain} (dOD : Ob_d p D) (ord : M.IsOrdinal α) :
    ∃ Q, Ob_d p Q ∧ GhWoodinNewRelation Z p D α Q := by
  obtainₛ W,un := ⟪D ∪ α⟫
  obtainₛ Q,rel,read := ⟪i,ξ ∈ W | i ∈ D ∧ ξ ∈ α ∧ ∃ A, GhWoodinLeastNew(p,i,α,A) ∧ ξ ∈ A⟫ using J
  have law : GhWoodinNewRelation Z p D α Q := ⟨rel.1,fun i ξ => (read i ξ).trans
    ⟨fun h => h.2.2,fun h => ⟨(un i).mpr (.inl h.1),(un ξ).mpr (.inr h.2.1),h⟩⟩⟩
  let φ : UnarySchema 3 := ⟨closedₛ ghWoodinNewRelation_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun n => [p,D,α].get n,fun _ => p⟩
  refine ⟨Q,?_,law⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p)
    (Fin.cases dOD (Fin.cases (ob_ordinal_l Z p ord) (fun i => i.elim0))))
  intro Q'
  have eq : φ.denote ρ Q' ↔ GhWoodinNewRelation Z p D α Q' := by
    simp only [φ,schema_eval,ghWoodinNewRelation_sat_l Z]
    rfl
  exact eq.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 law.1
    (fun i ξ => (h.2 i ξ).trans (law.2 i ξ).symm),fun e => e.symm ▸ law⟩

include Z in
theorem gh_woodin_index_preservation {w D U α p L : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (ord : M.IsOrdinal α) (inj : M.IsSetInjectionFromTo J L α w)
    (dOD : Ob_d p D) (uOD : Ob_d p U) :
    ∃ C, M.mem C U ∧ ∀ i, M.mem i C → ∀ q, KPair_d M q p i →
      ∀ A, M.MemberSubset A α → Hb_d q A → Hb_d p A := by
  obtain ⟨Q,qOD,law⟩ := gh_woodin_new_relation Z dOD ord
  obtain ⟨S,B,hs,ss,bu,hit⟩ := gh_woodin_majority_preservation Z ultra cc ord inj dOD uOD qOD
  obtainₛ E,er := ⟪i ∈ D | ∃ q A, kpair0_sat_l(q,p,i) ∧ GhWoodinNewSubset(p,q,α,A)⟫ using J
  obtainₛ C,cr := ⟪i ∈ D | i ∉ E⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have eu : ¬ M.mem E U := by
    intro eu
    obtain ⟨V,vu,ve,vb⟩ := ultra.1.2.2.2 E B eu bu
    obtain ⟨i,iv⟩ := ultra.2.1 V vu
    obtain ⟨id,q,A,pi,new⟩ := (er i).mp (ve i iv)
    obtain ⟨T,t⟩ := gh_woodin_least_new_exists Z pi new
    have tcopy := t
    obtain ⟨r,_,rp,_,tn,_⟩ := tcopy
    have eq : T = S := Z.1.eq_of_same_members T S fun ξ => by
      constructor
      · intro ξt
        have ξa := tn.1 ξ ξt
        exact (hit i (vb i iv) ξ ξa).mp ((law.2 i ξ).mpr ⟨id,ξa,T,t,ξt⟩)
      · intro ξs
        obtain ⟨_,_,Y,y,ξy⟩ := (law.2 i ξ).mp ((hit i (vb i iv) ξ (ss ξ ξs)).mpr ξs)
        exact (gh_woodin_least_new_unique Z y t) ▸ ξy
    exact tn.2.2 (eq.symm ▸ hs)
  have cu := (maximal_decides_d K pow ultra (fun i ie => ((er i).mp ie).1) cr).resolve_left eu
  refine ⟨C,cu,fun i ic q pair A sub ah => ?_⟩
  apply Classical.byContradiction
  intro nh
  exact ((cr i).mp ic).2 ((er i).mpr ⟨((cr i).mp ic).1,q,A,pair,sub,ah,nh⟩)

#print axioms gh_woodin_least_new_exists
#print axioms gh_woodin_least_new_unique
#print axioms gh_woodin_new_relation
#print axioms gh_woodin_index_preservation
end UltimateL.Intro.RankMarker
