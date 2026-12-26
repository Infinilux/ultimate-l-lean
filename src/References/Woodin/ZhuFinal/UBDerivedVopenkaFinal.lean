import UBDerivedVopenkaRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2000000

include Z ZE in
theorem vp_digit_image (e : FullMap M E) {a U H x : M.Domain}
    (typed : ∀ p,M.mem p U→∃ i k,M.mem i a∧KPair_d M p i k)
    (read : ∀ k,M.mem k x ↔ ∃ i,M.mem i H∧Rd_entry_d i k U) :
    (∀ p,E.mem p (e.map U)→∃ i k,E.mem i (e.map a)∧KPair_d E p i k) ∧
    (∀ k,E.mem k (e.map x) ↔ ∃ i,E.mem i (e.map H)∧Rd_entry_d i k (e.map U)) := by
  have ent i k := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 i k U
  refine ⟨?_,?_⟩
  · intro p pu
    obtain ⟨p',pu',rfl⟩ := (e.full U p).mp pu
    obtain ⟨i,k,ia,pair⟩ := typed p' pu'
    exact ⟨e.map i,e.map k,e.mem.mpr ia,
      (image_kpair_iff_l K ZE.1 e.map e.inj e.full).mp pair⟩
  · intro k
    constructor
    · intro kx
      obtain ⟨k',kx',rfl⟩ := (e.full x k).mp kx
      obtain ⟨i,ih,ik⟩ := (read k').mp kx'
      exact ⟨e.map i,e.mem.mpr ih,(ent i k').mp ik⟩
    · rintro ⟨i,ih,ik⟩
      obtain ⟨p,q,pq,ep,eq⟩ := image_entry_pull_l K ZE.1 e.map e.inj e.full ik
      exact eq ▸ e.mem.mpr ((read q).mpr ⟨p,e.mem.mp (ep.symm ▸ ih),pq⟩)

include Z ZE in
/-- A real captured by an actual old HOD-small Vopěnka forcing is
literally present in that forcing extension of the new HOD. The
only extra premises are that the old small poset/name belong to
the new HOD and that its subsets of the small carrier descend. -/
theorem vp_preserved_real_extension (e : FullMap M E) {S : M.Domain}
    {T : E.Domain} {a l z U : (hb_model_l Z S).Domain} {H x : M.Domain}
    (ord : Cond_order_d (hb_model_l Z S) a l z)
    (gen : Generic_d (hb_model_l Z S) a l z (fun q=>M.mem q.val H))
    (sub : M.MemberSubset H a.val)
    (typed : ∀ p,M.mem p U.val→∃ i k,M.mem i a.val∧KPair_d M p i k)
    (read : ∀ k,M.mem k x ↔ ∃ i,M.mem i H∧Rd_entry_d i k U.val)
    (ha : Hb_d T (e.map a.val)) (hl : Hb_d T (e.map l.val))
    (hz : Hb_d T (e.map z.val)) (hu : Hb_d T (e.map U.val))
    (preserve : ∀ D,E.MemberSubset D (e.map a.val)→Hb_d T D→
      ∃ D₀,Hb_d S D₀∧e.map D₀=D) :
    let N := hb_model_l ZE T
    let W := hb_model_zf_l ZE T
    let a' : N.Domain := ⟨e.map a.val,ha⟩
    let l' : N.Domain := ⟨e.map l.val,hl⟩
    let z' : N.Domain := ⟨e.map z.val,hz⟩
    let G := fun q : N.Domain=>E.mem q.val (e.map H)
    let Q := extension_l N W a' l' z' G
    Cond_order_d N a' l' z' ∧ Generic_d N a' l' z' G ∧
      ∃ j : FullMap Q E,(∃ y,j.map y=e.map x) ∧
        ∀ b y,Gval_d N a' l' z' G b y→j.map y=b.val := by
  intro N W a' l' z' G Q
  obtain ⟨o,g⟩ := vp_hod_generic_preserved Z ZE e ord gen sub ha hl hz preserve
  obtain ⟨ty,rd⟩ := vp_digit_image Z ZE e typed read
  let U' : N.Domain := ⟨e.map U.val,hu⟩
  exact ⟨o,g,vp_hod_read_member ZE T (D:=U') o g ((image_subset_iff_l e.map e.inj e.full).mpr sub) ty rd⟩

#print axioms vp_digit_image
#print axioms vp_preserved_real_extension
end UltimateL.HODSeat.RelativeDegree.Vopenka
