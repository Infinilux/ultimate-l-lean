import UBRelativeSectionCompareImage
import UBRelativeOrdinalOrder
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1700000

structure RelBoundedRank (X U δ k : M.Domain) : Prop where
  ordinal : M.IsOrdinal δ
  fn : M.IsSetFunctionFromTo J k X δ
  onto : M.IsSetSurjectiveOnto J k X δ
  read : ∀ g h a b,Rd_entry_d g a k→Rd_entry_d h b k→
    (a=b ↔ RelEq U g h) ∧ (M.mem a b ↔ RelLt U g h)

/-- The actual order-collapse of the bounded degree quotient gives
a literal rank on section functions. -/
theorem relative_bounded_rank_table {D F V U X Q L δ : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (order : ∀ q r,Rd_entry_d q r L↔M.mem q Q∧M.mem r Q∧RelClassLt U q r)
    (well : M.IsSetCodedWellOrder J L Q) (otp : M.IsWellOrderType J L Q δ) :
    ∃ k,RelBoundedRank Z X U δ k := by
  have oδ := otp.isOrdinal Z J well
  obtain ⟨C,coll,range⟩ := otp
  have cf : M.IsSetFunctionFromTo J C Q δ := ⟨coll.1,coll.2.1,fun q qq=>by
    obtain ⟨a,qa⟩ := (coll.2.1 q).mp qq
    exact ⟨a,(range a).mpr ⟨q,qa⟩,qa⟩⟩
  have inj (q r a b : M.Domain) (qa : Rd_entry_d q a C) (rb : Rd_entry_d r b C) (ab : a=b) : q=r := by
    have qq := cf.input_mem_of_pairMember qa
    have rq := cf.input_mem_of_pairMember rb
    have rel := well.1.2.2 q qq r rq
    rcases rel with eq|qr|rq'
    · exact Z.1.eq_of_same_members _ _ eq
    · have mem := (coll.2.2.2 r rq b rb a).mpr ⟨q,qq,qr,qa⟩
      exact (KP.mem_irrefl_d K a (ab.symm ▸ mem)).elim
    · have mem := (coll.2.2.2 q qq a qa b).mpr ⟨r,rq,rq',rb⟩
      exact (KP.mem_irrefl_d K a (ab.symm ▸ mem)).elim
  have read (q r a b : M.Domain) (qa : Rd_entry_d q a C) (rb : Rd_entry_d r b C) :
      M.mem a b ↔ Rd_entry_d q r L := by
    refine ⟨?_,fun qr=>(coll.2.2.2 r (cf.input_mem_of_pairMember rb) b rb a).mpr
      ⟨q,cf.input_mem_of_pairMember qa,qr,qa⟩⟩
    intro ab
    obtain ⟨s,sq,sr,sa⟩ := (coll.2.2.2 r (cf.input_mem_of_pairMember rb) b rb a).mp ab
    exact inj s q a a sa qa rfl ▸ sr
  obtainₛ (point) k,kf,kr := ⟪g ∈ X ↦ a ∈ δ | ∃ q∈Q,RelClass(U,X,g,q) ∧ rd_entry0_sat_l(q,a,C)⟫ using J
  case value =>
    intro g gx
    obtain ⟨q,gq⟩ := relative_class_exists Z U X g
    have qq := (quo q).mpr ⟨g,gx,gq⟩
    obtain ⟨a,aδ,qa⟩ := cf.2.2 q qq
    refine ⟨a,aδ,⟨q,qq,gq,qa⟩,?_⟩
    rintro b ⟨r,rq,gr,rb⟩
    have eq := relative_class_mod_eq Z ultra.1 secs gx gx gq gr
      (relEq_refl Z ultra.1 (fn0_function_l K ((secs g).mp gx).1))
    exact cf.1.2 _ _ _ qa (eq.symm ▸ rb)
  have onto a (aδ : M.mem a δ) : ∃ g,M.mem g X∧Rd_entry_d g a k := by
    obtain ⟨q,qa⟩ := (range a).mp aδ
    obtain ⟨g,gx,gq⟩ := (quo q).mp (cf.input_mem_of_pairMember qa)
    exact ⟨g,gx,(kr g a).mpr ⟨gx,q,cf.input_mem_of_pairMember qa,gq,qa⟩⟩
  refine ⟨k,⟨oδ,kf,onto,?_⟩⟩
  intro g h a b ga hb
  obtain ⟨gx,q,qq,gq,qa⟩ := (kr g a).mp ga
  obtain ⟨hx,r,rq,hr,rb⟩ := (kr h b).mp hb
  have gmem := class_contains Z ultra.1 secs gx gq
  have hmem := class_contains Z ultra.1 secs hx hr
  refine ⟨⟨?_,?_⟩,(read q r a b qa rb).trans ((order q r).trans
    ((and_iff_right qq).trans ((and_iff_right rq).trans
      (classLt_read Z ultra.1 secs quo qq rq gmem hmem))))⟩
  · intro eq
    have qr := inj q r a b qa rb eq
    exact ((gq h).mp (qr.symm ▸ hmem)).2
  · intro eq
    have qr := relative_class_mod_eq Z ultra.1 secs gx hx gq hr eq
    exact cf.1.2 _ _ _ qa (qr.symm ▸ rb)

#print axioms relative_bounded_rank_table
end UltimateL.HODSeat.RelativeDegree
