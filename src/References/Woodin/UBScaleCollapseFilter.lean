import UBScaleCollapseQueries
import YesMetaZFC.Model.Forcing.Proper.Elementary.Membership
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
section Native
variable {c X R : M.Domain} (source : Smem_d I c X R) (trans : M.TransitiveSet X)
local_alias "N" => smdl_structure_l I (R:=R) source.1.2.1
include source trans
theorem native_dense_code (B T z D : (N).Domain) :
    Dense_set_d M B.val T.val z.val D.val ↔ Dense_set_d N B T z D := by
  have inj : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I source trans
  have member {a b : (N).Domain} : M.mem a.val b.val ↔ (N).mem a b :=
    @image_member_l N M Subtype.val inj full a b
  have edge := smem_entry_l I source.1 source.2 trans
  have below (p q : (N).Domain) : Below_d N B T z p q ↔ Below_d M B.val T.val z.val p.val q.val :=
    and_congr member.symm (and_congr (not_congr inj.eq_iff.symm) (edge p q T))
  constructor
  · intro h
    refine ⟨fun p hp => ⟨member.mp (h.1 p.val (member.mpr hp)).1,
      fun eq => (h.1 p.val (member.mpr hp)).2 (congrArg Subtype.val eq)⟩,?_⟩
    intro p hp nz
    obtain_dep ⟨q,qp,qD⟩ := h.2 p.val (member.mpr hp) (fun eq => nz (inj eq))
    obtain_dep ⟨r,_,eq⟩ := (full B q).mp qp.1
    subst q
    exact ⟨r,(below r p).mpr qp,member.mp qD⟩
  · intro h
    constructor
    · intro p hp
      obtain_dep ⟨q,hq,eq⟩ := (full D p).mp hp
      subst p
      exact ⟨member.mpr (h.1 q hq).1,fun eq => (h.1 q hq).2 (inj eq)⟩
    · intro p hp nz
      obtain_dep ⟨q,hq,eq⟩ := (full B p).mp hp
      subst p
      obtain_dep ⟨r,rq,rD⟩ := h.2 q hq (fun eq => nz (congrArg Subtype.val eq))
      exact ⟨r.val,(below r q).mp rq,member.mpr rD⟩

end Native
variable {ω X N B F j c R d S : M.Domain}
    (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (dst : Smem_d I d B S) (tb : M.TransitiveSet B)
    (iso : Mc_iso_d N B F)
    (back : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F)
    (emb : Smap_d I ω d c B X j)
    (sub : M.MemberSubset N X)
include Z hw src tr dst tb iso back emb sub in
theorem collapse_entry_iff {p q T p' q' T' : M.Domain}
    (pp : Rd_entry_d p p' F) (qq : Rd_entry_d q q' F) (tt : Rd_entry_d T T' F) :
    Rd_entry_d p' q' T' ↔ Rd_entry_d p q T := by
  let aa : Fin 3 → M.Domain := fun i => [p,q,T].get i
  let bb : Fin 3 → M.Domain := fun i => [p',q',T'].get i
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have hc : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have hd : φ.IsDelta0 := rd_entry0_delta_l ..
  have ab : ∀ i, Rd_entry_d (aa i) (bb i) F := Fin.cases pp (Fin.cases qq (Fin.cases tt (fun i=>i.elim0)))
  have ax i := sub (aa i) (iso.function.bound_l (ab i)).1
  have bx i := (iso.function.bound_l (ab i)).2
  exact (rd_entry0_sat_l Z.1 (⟨bb,fun _=>B⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((shellSat_absolute_delta Z dst tb φ hc hd bb bx).symm.trans
      ((collapse_relative Z hw src tr dst tb iso back emb φ hc aa bb ax ab).trans
        ((shellSat_absolute_delta Z src tr φ hc hd aa ax).trans
          (rd_entry0_sat_l Z.1 (⟨aa,fun _=>X⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)))))

include Z hw src tr dst tb iso back emb sub in
theorem collapse_dense_iff {Q T D Q' T' D' : M.Domain}
    (qq : Rd_entry_d Q Q' F) (tt : Rd_entry_d T T' F) (dd : Rd_entry_d D D' F) :
    Dense_set_d M Q' T' Q' D' ↔ Dense_set_d M Q T Q D := by
  let aa : Fin 3 → (smdl_structure_l I (R:=R) src.1.2.1).Domain :=
    fun i => [⟨Q,sub Q (iso.function.bound_l qq).1⟩,⟨T,sub T (iso.function.bound_l tt).1⟩,⟨D,sub D (iso.function.bound_l dd).1⟩].get i
  let bb : Fin 3 → (smdl_structure_l I (R:=S) dst.1.2.1).Domain :=
    fun i => [⟨Q',(iso.function.bound_l qq).2⟩,⟨T',(iso.function.bound_l tt).2⟩,⟨D',(iso.function.bound_l dd).2⟩].get i
  let φ : Formula 1 3 := dense_set_m (.bound 0) (.bound 1) (.bound 0) (.bound 2)
  have hc : φ.FreeClosed := dense_set_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have rows : ∀ i, M.PairMember I (bb i).val (aa i).val j := Fin.cases ((back _ _).mpr qq)
    (Fin.cases ((back _ _).mpr tt) (Fin.cases ((back _ _).mpr dd) (fun i=>i.elim0)))
  let ρ : Env _ 3 := ⟨bb,fun _ => bb 0⟩
  let η : Env _ 3 := ⟨aa,fun _ => aa 0⟩
  exact (native_dense_code Z dst tb (bb 0) (bb 1) (bb 0) (bb 2)).trans
    ((dense_set_sat_l _ (smem_ext_l I dst.1 dst.2 tb Z.1) ρ (.bound 0) (.bound 1) (.bound 0) (.bound 2)).symm.trans
      ((smap_source_l I Z hw dst.1 src.1 emb φ hc ρ η rows).trans
        ((dense_set_sat_l _ (smem_ext_l I src.1 src.2 tr Z.1) η (.bound 0) (.bound 1) (.bound 0) (.bound 2)).trans
          (native_dense_code Z src tr (aa 0) (aa 1) (aa 0) (aa 2)).symm)))

#print axioms native_dense_code
#print axioms collapse_entry_iff
#print axioms collapse_dense_iff
end UltimateL.HODSeat.UBScaleSource
