import UBDerivedVopenkaCountable
import UBDerivedHODGenericPreserved
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

theorem vp_enum_hod {A C q a f : M.Domain}
    (carrier : VpCarrier Z S A C) (ce : VpCanonicalEnum Z S C q a f) :
    Hb_d S f := by
  apply ha_of_members_l Z (oa_bracket_l.mpr ((ob_code_l J Z).mpr ⟨q,ce.1.2.2⟩))
  intro p pf
  obtain ⟨i,j,h⟩ := ce.1.2.1.1.1.1.1 p pf
  have ai := ce.1.2.1.1.1.input_mem_of_pairMember (show Rd_entry_d i j f from ⟨p,h,pf⟩)
  have jc := ce.1.2.1.1.1.output_mem_of_pairMember (show Rd_entry_d i j f from ⟨p,h,pf⟩)
  obtain ⟨B,b⟩ := (carrier j).mp jc
  exact ha_kpair_l Z (ha_ordinal_l Z false S (ce.1.1.mem ai))
    (ha_ordinal_l Z false S (vp_code_ordinal Z b)) h

/-- Re-index an OD-basis forcing inside actual HOD, not only in the
ambient universe. Both the literal inclusion law and digit table
are read on the new ordinal index. -/
theorem vp_hod_ordinal_rows {A C q a f L z T w : M.Domain}
    (od : Ob_d S A) (car : VpCarrier Z S A C)
    (ce : VpCanonicalEnum Z S C q a f)
    (law : VpOrder Z S A C L) (zt : M.mem z C)
    (name : VpName Z S A C w T) (hw : M.IsOmega w) :
    ∃ l b U,Hb_d S l ∧ Hb_d S b ∧ Hb_d S U ∧ M.mem b a ∧ Rd_entry_d b z f ∧
      (∀ i j,Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L) ∧
      (∀ i k,Rd_entry_d i k U ↔ ∃ p,Rd_entry_d i p f ∧ Rd_entry_d p k T) ∧
      (∀ p,M.mem p U→∃ i k,KPair_d M p i k) := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have zfH : (N).Models ZF := W
  have extH : Extensional N := W.1
  let I := kp_pair_l (ZF.modelsKP W)
  let a' : (N).Domain := ⟨a,ha_ordinal_l Z false S ce.1.1⟩
  let f' : (N).Domain := ⟨f,vp_enum_hod Z S car ce⟩
  let L' : (N).Domain := ⟨L,vp_order_hod Z od car law⟩
  let T' : (N).Domain := ⟨T,vp_name_hod Z od hw car name⟩
  let w' : (N).Domain := ⟨w,ha_ordinal_l Z false S (hw.isOrdinal K)⟩
  obtain ⟨P,prod⟩ := KP.kprod_exists_l (ZF.modelsKP W) w' w'
  obtainₛ l,lt,ll := ⟪i,j ∈ a' | ∃ p q,rd_entry0_sat_l(i,p,f') ∧
    rd_entry0_sat_l(j,q,f') ∧ rd_entry0_sat_l(p,q,L')⟫ using I
  obtainₛ B,bb := ⟪a' ∪ P⟫
  obtainₛ U,ut,uu := ⟪i,k ∈ B | ∃ p,rd_entry0_sat_l(i,p,f') ∧ rd_entry0_sat_l(p,k,T')⟫ using I
  obtain ⟨b,ba,bz⟩ := ce.1.2.1.2 z zt
  have entry (i j t : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i j t
  refine ⟨l.val,b,U.val,l.property,ha_ordinal_l Z false S (ce.1.1.mem ba),
    U.property,ba,bz,?_,?_,?_⟩
  · intro i j
    constructor
    · intro ij
      obtain ⟨i',j',ij',ei,ej⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=l) ij
      obtain ⟨_,_,p,q,ip,jq,pq⟩ := (ll i' j').mp ij'
      change i'.val=i at ei
      change j'.val=j at ej
      exact ⟨p.val,q.val,ei ▸ (entry i' p f').mp ip,ej ▸ (entry j' q f').mp jq,(entry p q L').mp pq⟩
    · rintro ⟨p,q,ip,jq,pq⟩
      obtain ⟨i',p',ip',ei,ep⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=f') ip
      obtain ⟨j',q',jq',ej,eq⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=f') jq
      change i'.val=i at ei
      change j'.val=j at ej
      change p'.val=p at ep
      change q'.val=q at eq
      have pq' : Rd_entry_d p' q' L' := (entry p' q' L').mpr (show Rd_entry_d p'.val q'.val L from ep.symm ▸ eq.symm ▸ pq)
      have ia : (N).mem i' a' := show M.mem i'.val a from ei.symm ▸ ce.1.2.1.1.1.input_mem_of_pairMember ip
      have ja : (N).mem j' a' := show M.mem j'.val a from ej.symm ▸ ce.1.2.1.1.1.input_mem_of_pairMember jq
      exact ei ▸ ej ▸ (entry i' j' l).mp ((ll i' j').mpr ⟨ia,ja,p',q',ip',jq',pq'⟩)
  · intro i k
    constructor
    · intro ik
      obtain ⟨i',k',ik',ei,ek⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=U) ik
      obtain ⟨_,_,p,ip,pk⟩ := (uu i' k').mp ik'
      exact ⟨p.val,ei ▸ (entry i' p f').mp ip,ek ▸ (entry p k' T').mp pk⟩
    · rintro ⟨p,ip,pk⟩
      obtain ⟨i',p',ip',ei,ep⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=f') ip
      obtain ⟨p'',k',pk',ep',ek⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (F:=T') pk
      have same := e.inj (ep.trans ep'.symm)
      subst p''
      change i'.val=i at ei
      change k'.val=k at ek
      have ia : (N).mem i' a' := show M.mem i'.val a from ei.symm ▸ ce.1.2.1.1.1.input_mem_of_pairMember ip
      obtain ⟨n,m,pair,yes⟩ := (name.1 p k).mp pk
      obtain ⟨n',m',pair',en,em⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full
        (show KPair_d M k'.val n m from ek.symm ▸ pair)
      change n'.val=n at en
      change m'.val=m at em
      have kP : (N).mem k' P := (prod k').mpr ⟨n',show M.mem n'.val w from en.symm ▸ yes.2.1,
        m',show M.mem m'.val w from em.symm ▸ yes.2.2.1,pair'⟩
      exact ei ▸ ek ▸ (entry i' k' U).mp ((uu i' k').mpr ⟨(bb i').mpr (.inl ia),(bb k').mpr (.inr kP),p',ip',pk'⟩)
  · intro p pu
    let p' : (N).Domain := ⟨p,ha_trans_l U.property pu⟩
    obtain ⟨i,j,ij⟩ := ut.1 p' pu
    exact ⟨i.val,j.val,(image_kpair_iff_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mp ij⟩

#print axioms vp_enum_hod
#print axioms vp_hod_ordinal_rows
end UltimateL.HODSeat.RelativeDegree.Vopenka
