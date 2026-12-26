import UltimateL_WoodinGHLimitRud
import UltimateL_WoodinGHLimitCross
import UltimateL_WoodinGHLimitBasisTag
import UltimateL_WoodinGHRealSeed
import UltimateL_WoodinRemark44ContinuousPreimages

/-! At a positive limit the plain relative stage contains every
continuous preimage whose concrete closed-code basis is carried. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
open UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

omit Z in
private noncomputable def ghLimitPreimageFormula : Formula 1 10 :=
  .existsMem (.bound 3) (.conj (.mem .newest (.bound 2))
    (decodes_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
      (.bound 3) (.bound 1) .newest .newest))

omit Z in
private theorem ghLimitPreimage_closed : ghLimitPreimageFormula.FreeClosed :=
  (Formula.existsMem_freeClosed ..).mpr ⟨rfl,⟨⟨rfl,rfl⟩,
    decodes_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩

omit Z in
private noncomputable def ghLimitPreimageSchema : Delta0UnarySchema 9 where
  code := closedₛ[ghLimitPreimage_closed] ghLimitPreimageFormula
  delta0 := by
    rw [Definitional.ClosedFormula.erase_of_open]
    unfold ghLimitPreimageFormula
    exact .existsMem _ (.conj (.mem _ _) (decodes_delta ..))

/-- Ordinary continuous reduction is an actual set of the selected
plain limit hierarchy, not merely an external function between points. -/
theorem gh_limit_continuous_preimage {β S Y R A f : M.Domain} {b : UltimateL.Intro.Wadge.Basis M}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M := M) S β Y)
    (rY : M.mem R Y) (aY : M.mem A Y)
    (carried : M.mem b.w Y ∧ M.mem b.T Y ∧ M.mem b.U Y ∧ M.mem b.V Y ∧
      M.mem b.E Y ∧ M.mem b.d Y)
    (basis : b.Valid Z R) (cont : Cont_d I b.T R f) :
    ∃ B, M.mem B Y ∧ Ip_d I R f A B := by
  obtain ⟨c,cR,code⟩ := continuous_baire_graph_real_code Z basis cont
  have cY := (ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2) R rY c cR
  let ρ : Env M 9 := ⟨fun i => [A,c,R,b.w,b.T,b.U,b.V,b.E,b.d].get i,fun _ => R⟩
  obtain ⟨B,bY,read⟩ := plain_jensen_limit_separation Z lim trS lev rY ghLimitPreimageSchema ρ
    (Fin.cases aY (Fin.cases cY (Fin.cases rY (Fin.cases carried.1 (Fin.cases carried.2.1
      (Fin.cases carried.2.2.1 (Fin.cases carried.2.2.2.1 (Fin.cases carried.2.2.2.2.1
        (Fin.cases carried.2.2.2.2.2 (fun i => i.elim0))))))))))
  refine ⟨B,bY,fun x => (read x).trans (and_congr_right (fun xR => ?_))⟩
  have law : ghLimitPreimageSchema.toUnarySchema.denote ρ x ↔
      ∃ y, M.mem y R ∧ M.mem y A ∧ UltimateL.Intro.Wadge.Read b c x y y := by
    simp only [schema_read,ghLimitPreimageSchema,ghLimitPreimageFormula,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,decodes_sat_l Z.1]
    rfl
  exact law.trans ⟨fun ⟨y,yR,yA,rd⟩ => ⟨y,(code x xR y yR y yR).mp rd,yA⟩,
    fun ⟨y,xy,yA⟩ => ⟨y,cont.1.output_mem_of_pairMember xy,yA,
      (code x xR y (cont.1.output_mem_of_pairMember xy) y (cont.1.output_mem_of_pairMember xy)).mpr xy⟩⟩


/-- Cross-membership uses the actual Wadge reduction code and a genuine
seed. Every parameter still appearing is explicit and stays internal. -/
theorem gh_limit_seed_of_preimage {β S T Y R A B D f : M.Domain} {b : UltimateL.Intro.Wadge.Basis M}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M := M) S β Y)
    (rY : M.mem R Y) (aY : M.mem A Y) (dY : M.mem D Y) (tR : Tc_d (M := M) R D)
    (carried : M.mem b.w Y ∧ M.mem b.T Y ∧ M.mem b.U Y ∧ M.mem b.V Y ∧
      M.mem b.E Y ∧ M.mem b.d Y)
    (basis : b.Valid Z R) (cont : Cont_d I b.T R f)
    (pre : Ip_d I R f A B) (seed : UltimateL.Intro.Seed (M := M) B R T) :
    M.mem T Y := by
  obtain ⟨C,cY,hC⟩ := gh_limit_continuous_preimage Z lim trS lev rY aY carried basis cont
  have eq : C = B := Z.1.eq_of_same_members C B (fun x => (hC x).trans (pre x).symm)
  have bY : M.mem B Y := eq ▸ cY
  obtain ⟨T',tY,ts⟩ := gh_rud_closed_real_seed Z (plain_jensen_limit_rud Z lim lev) tR rY bY dY
    (fun x hx => ((pre x).mp hx).1)
  exact ts.unique Z seed ▸ tY


/-- Complements cause no change to the seed comparison. This signed
form is what the ordinal Wadge quotient uses. -/
theorem gh_limit_seed_of_signed_preimage {β S T Y R A B D : M.Domain} {b : UltimateL.Intro.Wadge.Basis M}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M := M) S β Y)
    (rY : M.mem R Y) (aY : M.mem A Y) (dY : M.mem D Y) (tR : Tc_d (M := M) R D)
    (carried : M.mem b.w Y ∧ M.mem b.T Y ∧ M.mem b.U Y ∧ M.mem b.V Y ∧
      M.mem b.E Y ∧ M.mem b.d Y) (basis : b.Valid Z R)
    (reduction : (∃ f, Cont_d I b.T R f ∧ Ip_d I R f A B) ∨
      (∃ A' f, Cm_d R A A' ∧ Cont_d I b.T R f ∧ Ip_d I R f A' B))
    (seed : UltimateL.Intro.Seed (M := M) B R T) : M.mem T Y := by
  rcases reduction with ⟨f,fC,h⟩ | ⟨A',f,hA,fC,h⟩
  · exact gh_limit_seed_of_preimage Z lim trS lev rY aY dY tR carried basis fC h seed
  · obtain ⟨C,cY,hC⟩ := (plain_jensen_limit_rud Z lim lev).exists_l (ZF.modelsKP Z) .diff rY aY rY
    have comp : Cm_d R A C := hC
    have eq := cm_unique_l Z.1 comp hA
    exact gh_limit_seed_of_preimage Z lim trS lev rY (eq ▸ cY) dY tR carried basis fC h seed


/-- Signed Wadge reduction between actual sets of the same real
space. A reduction to the complement is allowed, so this represents
the paired-degree preorder rather than one choice of sign. -/
def GhSignedReducible (R F B A : M.Domain) : Prop :=
  (∃ f, Cont_d I F R f ∧ Ip_d I R f A B) ∨
    (∃ A' f, Cm_d R A A' ∧ Cont_d I F R f ∧ Ip_d I R f A' B)

/-- The exact candidate-invariance required by selected-limit GH:
mutually signed reducible seeds with the same genuine limit index
have identical actual carriers, under the two transported positive
certificates. No equality of arbitrary small layers is asserted. -/
theorem gh_limit_eq_of_mutual_reductions {β S T Y U R A B : M.Domain}
    {p q : UltimateL.Intro.Wadge.Basis M}
    (lim : M.IsLimitOrdinal β) (s : UltimateL.Intro.Seed (M := M) A R S)
    (t : UltimateL.Intro.Seed (M := M) B R T)
    (left : Ja_d (M := M) S β Y) (right : Ja_d (M := M) T β U)
    (readyL : LimitCrossValues_d β Y) (readyR : LimitCrossValues_d β U)
    (bp : p.Valid Z R) (bq : q.Valid Z R)
    (hp : M.mem p.w Y ∧ M.mem p.T Y ∧ M.mem p.U Y ∧ M.mem p.V Y ∧
      M.mem p.E Y ∧ M.mem p.d Y)
    (hq : M.mem q.w U ∧ M.mem q.T U ∧ M.mem q.U U ∧ M.mem q.V U ∧
      M.mem q.E U ∧ M.mem q.d U)
    (ba : GhSignedReducible Z R p.T B A)
    (ab : GhSignedReducible Z R q.T A B) :
    Y = U := by
  let K := ZF.models_kpi_l Z
  have ss := ja_seed_l S K left.2
  have tt := ja_seed_l T K right.2
  obtain ⟨a,pairA,tcS⟩ := s
  obtain ⟨b,pairB,tcT⟩ := t
  have rY := ss R (tcS.1 a tcS.2.1 R ((pairA R).mpr (.inr rfl)))
  have rU := tt R (tcT.1 b tcT.2.1 R ((pairB R).mpr (.inr rfl)))
  have aY := ss A (tcS.1 a tcS.2.1 A ((pairA A).mpr (.inl rfl)))
  have bU := tt B (tcT.1 b tcT.2.1 B ((pairB B).mpr (.inl rfl)))
  obtain ⟨D,dY,_,tcD⟩ := gh_rud_closed_real_core Z bp.reals (plain_jensen_limit_rud Z lim left) rY
  obtain ⟨E,eU,_,tcE⟩ := gh_rud_closed_real_core Z bq.reals (plain_jensen_limit_rud Z lim right) rU
  have tY := gh_limit_seed_of_signed_preimage Z lim tcS.1 left rY aY dY tcD hp bp ba ⟨b,pairB,tcT⟩
  have sU := gh_limit_seed_of_signed_preimage Z lim tcT.1 right rU bU eU tcE hq bq ab ⟨a,pairA,tcS⟩
  exact ja_limit_eq_of_cross_values Z lim (ja_transitive_l S K tcS.1 left.2)
    (ja_transitive_l T K tcT.1 right.2) tY sU readyL readyR left right


/-- Read both bases natively and compare the actual stages using one
ordinary finite-sequence space of the ambient AD model. -/
theorem gh_limit_eq_of_native_mutual {β w R F A B S T Y U : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F)
    (lim : M.IsLimitOrdinal β) (s : UltimateL.Intro.Seed (M := M) A R S)
    (t : UltimateL.Intro.Seed (M := M) B R T)
    (left : Ja_d (M := M) S β Y) (right : Ja_d (M := M) T β U)
    (sY : M.mem S Y) (tU : M.mem T U)
    (readyL : LimitCrossValues_d β Y) (readyR : LimitCrossValues_d β U)
    (basisL : GhHasBasis_d (M := rt_model_l Y (show Nonempty {v // M.mem v Y} from ⟨⟨S,sY⟩⟩)) ⟨S,sY⟩)
    (basisR : GhHasBasis_d (M := rt_model_l U (show Nonempty {v // M.mem v U} from ⟨⟨T,tU⟩⟩)) ⟨T,tU⟩)
    (ba : GhSignedReducible Z R F B A) (ab : GhSignedReducible Z R F A B) :
    Y = U := by
  let K := ZF.models_kpi_l Z
  have rS : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := s
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have rT : M.mem R T := by
    obtain ⟨p,pair,tc⟩ := t
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have trY := ja_transitive_l S K s.transitive left.2
  have trU := ja_transitive_l T K t.transitive right.2
  obtain ⟨_,_,wY,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim left) (trY S sY R rS)
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim right) (trU T tU R rT)
  obtain ⟨p,bp,hp⟩ := gh_basis_of_native Z real trY sY rS wY basisL
  obtain ⟨q,bq,hq⟩ := gh_basis_of_native Z real trU tU rT wU basisR
  have ep : p.w = w := bp.reals.1.eq_l Z.1 real.1
  have eq : q.w = w := bq.reals.1.eq_l Z.1 real.1
  have epT : p.T = F := Z.1.eq_of_same_members _ _ fun u => ((ep ▸ bp.finite) u).trans (finite u).symm
  have eqT : q.T = F := Z.1.eq_of_same_members _ _ fun u => ((eq ▸ bq.finite) u).trans (finite u).symm
  exact gh_limit_eq_of_mutual_reductions Z lim s t left right readyL readyR bp bq hp hq
    (epT.symm ▸ ba) (eqT.symm ▸ ab)

end UltimateL.Intro.Remark44.Bounded




