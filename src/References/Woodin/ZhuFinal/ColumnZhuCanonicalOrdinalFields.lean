import ColumnZhuCanonicalRows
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
set_option maxHeartbeats 3000000

set_predicate VpOrdinalAtom / vpOrdinalAtom_m (U G f Q t k r s) in M :=
  ⟪∃ p ∈ Q,∃ q ∈ Q,rd_entry0_sat_l(p,r,f) ∧ rd_entry0_sat_l(q,s,f) ∧ VpQAtom(U,G,t,k,p,q)⟫

set_predicate VpCanonOrdinalFields / vpCanonOrdinalFields_m (δ f U G Q Kd t0 t1 t2 t3 t4 t5 k0 C B L z E T) in M using Z.1,J :=
  ⟪(∀r,r ∈ C ↔ r ∈ δ ∧ VpOrdinalAtom(U,G,f,Q,t0,k0,r,r)) ∧
    (∀r,r ∈ B ↔ r ∈ δ ∧ VpOrdinalAtom(U,G,f,Q,t1,k0,r,r)) ∧ z ∈ δ ∧
    (∀r ∈ δ,VpOrdinalAtom(U,G,f,Q,t2,k0,r,r) ↔ Formula.satisfies_extensionalEq_iff_eq(r,z)) ∧
    (∀v,v ∈ L ↔ ∃ r ∈ δ,∃s ∈ δ,kpair0_sat_l(v,r,s) ∧ VpOrdinalAtom(U,G,f,Q,t3,k0,r,s)) ∧
    (∀v,v ∈ E ↔ ∃ r ∈ δ,∃s ∈ δ,kpair0_sat_l(v,r,s) ∧ VpOrdinalAtom(U,G,f,Q,t4,k0,r,s)) ∧
    (∀v,v ∈ T ↔ ∃ r ∈ δ,∃k ∈ Kd,kpair0_sat_l(v,r,k) ∧ VpOrdinalAtom(U,G,f,Q,t5,k,r,r))⟫

theorem vp_ordinal_atom_read {δ f U G Q t k r s p q : M.Domain}
    (fb : M.IsSetBijectionFromTo J f Q δ) (pr : Rd_entry_d p r f) (qs : Rd_entry_d q s f) :
    VpOrdinalAtom U G f Q t k r s ↔ VpQAtom U G t k p q := by
  constructor
  · rintro ⟨p',_,q',_,pr',qs',h⟩
    exact fb.1.2 p' p r pr' pr ▸ fb.1.2 q' q s qs' qs ▸ h
  · intro h
    exact ⟨p,fb.1.1.input_mem_of_pairMember pr,q,fb.1.1.input_mem_of_pairMember qs,pr,qs,h⟩

include Z in
theorem vp_canon_ordinal_fields {δ f U G Q Kd t0 t1 t2 t3 t4 t5 k0 C B L z E T : M.Domain}
    (fb : M.IsSetBijectionFromTo J f Q δ)
    (fields : VpQFields U G Q Kd t0 t1 t3 t4 t5 k0 C B L E T)
    (zQ : M.mem z Q)
    (bottom : ∀ q,M.mem q Q → (VpQAtom U G t2 k0 q q ↔ q=z)) :
    ∃ C' B' L' z' E' T',VpCanonOrdinalFields δ f U G Q Kd t0 t1 t2 t3 t4 t5 k0 C' B' L' z' E' T' ∧
      VpRelabelCode f C B L z E T C' B' L' z' E' T' ∧
      ∀ r k,Rd_entry_d r k T' → ∃ q,Rd_entry_d q r f ∧ Rd_entry_d q k T := by
  obtainₛ C',cr := ⟪r ∈ δ | VpOrdinalAtom(U,G,f,Q,t0,k0,r,r)⟫
  obtainₛ B',br := ⟪r ∈ δ | VpOrdinalAtom(U,G,f,Q,t1,k0,r,r)⟫
  obtain ⟨z',z'δ,zz'⟩ := fb.1.1.2.2 z zQ
  obtainₛ L',lrel,lr := ⟪r,s ∈ δ | VpOrdinalAtom(U,G,f,Q,t3,k0,r,s)⟫ using J
  obtainₛ E',erel,er := ⟪r,s ∈ δ | VpOrdinalAtom(U,G,f,Q,t4,k0,r,s)⟫ using J
  obtain ⟨P,pp⟩ := KP.kprod_exists_l K δ Kd
  obtainₛ T',tr := ⟪v ∈ P | ∃ r k,kpair0_sat_l(v,r,k) ∧ VpOrdinalAtom(U,G,f,Q,t5,k,r,r)⟫
  have tt v : M.mem v T' ↔ ∃ r,M.mem r δ ∧ ∃ k,M.mem k Kd ∧ KPair_d M v r k ∧ VpOrdinalAtom U G f Q t5 k r r := by
    constructor
    · intro vt
      obtain ⟨vp,r,k,vk,h⟩ := (tr v).mp vt
      obtain ⟨r',rd,k',kk,vk'⟩ := (pp v).mp vp
      obtain ⟨rfl,rfl⟩ := J.injective vk vk'
      exact ⟨r,rd,k,kk,vk,h⟩
    · rintro ⟨r,rd,k,kk,vk,h⟩
      exact (tr v).mpr ⟨(pp v).mpr ⟨r,rd,k,kk,vk⟩,r,k,vk,h⟩
  have tl r k : Rd_entry_d r k T' ↔ M.mem r δ ∧ M.mem k Kd ∧ VpOrdinalAtom U G f Q t5 k r r := by
    constructor
    · rintro ⟨v,vk,vt⟩
      obtain ⟨r',rd,k',kk,vk',h⟩ := (tt v).mp vt
      obtain ⟨rfl,rfl⟩ := J.injective vk vk'
      exact ⟨rd,kk,h⟩
    · rintro ⟨rd,kk,h⟩
      obtain ⟨v,vk⟩ := J.total r k
      exact ⟨v,vk,(tt v).mpr ⟨r,rd,k,kk,vk,h⟩⟩
  have lmem v : M.mem v L' ↔ ∃ r,M.mem r δ ∧ ∃ s,M.mem s δ ∧ KPair_d M v r s ∧ VpOrdinalAtom U G f Q t3 k0 r s := by
    constructor
    · intro vl
      obtain ⟨r,s,vrs⟩ := lrel.1 v vl
      obtain ⟨rd,sd,h⟩ := (lr r s).mp ⟨v,vrs,vl⟩
      exact ⟨r,rd,s,sd,vrs,h⟩
    · rintro ⟨r,rd,s,sd,vrs,h⟩
      obtain ⟨v',vrs',vl⟩ := (lr r s).mpr ⟨rd,sd,h⟩
      exact kpair_unique_l M Z.1 vrs' vrs ▸ vl
  have emem v : M.mem v E' ↔ ∃ r,M.mem r δ ∧ ∃ s,M.mem s δ ∧ KPair_d M v r s ∧ VpOrdinalAtom U G f Q t4 k0 r s := by
    constructor
    · intro ve
      obtain ⟨r,s,vrs⟩ := erel.1 v ve
      obtain ⟨rd,sd,h⟩ := (er r s).mp ⟨v,vrs,ve⟩
      exact ⟨r,rd,s,sd,vrs,h⟩
    · rintro ⟨r,rd,s,sd,vrs,h⟩
      obtain ⟨v',vrs',ve⟩ := (er r s).mpr ⟨rd,sd,h⟩
      exact kpair_unique_l M Z.1 vrs' vrs ▸ ve
  have bottom' r (rd : M.mem r δ) : VpOrdinalAtom U G f Q t2 k0 r r ↔ r=z' := by
    obtain ⟨q,qQ,qr⟩ := fb.2 r rd
    exact (vp_ordinal_atom_read Z fb qr qr).trans ((bottom q qQ).trans
      ⟨fun eq => by subst q; exact fb.1.1.1.2 _ _ _ qr zz',
        fun eq => fb.1.2 q z r qr (eq.symm ▸ zz')⟩)
  have transfer (q r : M.Domain) (qr : Rd_entry_d q r f) (t k : M.Domain) :
      VpOrdinalAtom U G f Q t k r r ↔ VpQAtom U G t k q q :=
    vp_ordinal_atom_read Z fb qr qr
  refine ⟨C',B',L',z',E',T',⟨cr,br,z'δ,bottom',lmem,emem,tt⟩,
    ⟨?_,?_,zz',?_,?_,?_⟩,fun r k rk=>?_⟩
  · intro q r qr
    exact (fields.cond q).trans ((and_iff_right (fb.1.1.input_mem_of_pairMember qr)).trans
      ((transfer q r qr t0 k0).symm.trans ((and_iff_right (fb.1.1.output_mem_of_pairMember qr)).symm.trans (cr r).symm)))
  · intro q r qr
    exact (fields.dense q).trans ((and_iff_right (fb.1.1.input_mem_of_pairMember qr)).trans
      ((transfer q r qr t1 k0).symm.trans ((and_iff_right (fb.1.1.output_mem_of_pairMember qr)).symm.trans (br r).symm)))
  · intro p q r s pr qs
    exact (fields.order p q).trans ((and_iff_right (fb.1.1.input_mem_of_pairMember pr)).trans
      ((and_iff_right (fb.1.1.input_mem_of_pairMember qs)).trans ((vp_ordinal_atom_read Z fb pr qs).symm.trans
        ((and_iff_right (fb.1.1.output_mem_of_pairMember qs)).symm.trans
          ((and_iff_right (fb.1.1.output_mem_of_pairMember pr)).symm.trans (lr r s).symm)))))
  · intro p q r s pr qs
    exact (fields.incidence p q).trans ((and_iff_right (fb.1.1.input_mem_of_pairMember pr)).trans
      ((and_iff_right (fb.1.1.input_mem_of_pairMember qs)).trans ((vp_ordinal_atom_read Z fb pr qs).symm.trans
        ((and_iff_right (fb.1.1.output_mem_of_pairMember qs)).symm.trans
          ((and_iff_right (fb.1.1.output_mem_of_pairMember pr)).symm.trans (er r s).symm)))))
  · intro q r k qr
    exact (fields.digits q k).trans ((and_iff_right (fb.1.1.input_mem_of_pairMember qr)).trans
      ((and_congr_right fun _ => (vp_ordinal_atom_read Z fb qr qr).symm).trans
        ((and_iff_right (fb.1.1.output_mem_of_pairMember qr)).symm.trans (tl r k).symm)))
  · obtain ⟨rd,kk,h⟩ := (tl r k).mp rk
    obtain ⟨q,qQ,qr⟩ := fb.2 r rd
    exact ⟨q,qr,(fields.digits q k).mpr ⟨qQ,kk,(vp_ordinal_atom_read Z fb qr qr).mp h⟩⟩

#print axioms vp_canon_ordinal_fields
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

