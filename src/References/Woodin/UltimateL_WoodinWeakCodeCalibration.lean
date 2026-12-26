import UltimateL_Intro_WeakQuery
import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.Model.SetTheory.Embedding.Reflect
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # Calibration of a fixed relative ordinal code

A raw ordinal index is not a formula interpreted in the whole universe.
It decodes to an internal program and evaluates over one specified
cumulative rank. We transport that internal program and its Boolean
truth table along a full map. If the selected rank is the actual target
rank, the *same* ordinal code evaluates to the image payload.

This does not identify the re-computed `Γ∞` or the selected rank across
a forcing that adds reals. Those are substantive inputs to the
generically correct hull and tree production argument.
-/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v

variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

private theorem number_node_image {c z : M.Domain}
    (h : Sc_node_d I c z) : Sc_node_d J (e.map c) (e.map z) := by
  obtain ⟨k,p,i,j,t,hc,hp,ht,hz⟩ := h
  exact ⟨e.map k,e.map p,e.map i,e.map j,e.map t,image_kpair_l e.map e.full hc,
    image_kpair_l e.map e.full hp,oc_pair_image_l Z W e.map e.inj e.full ht,
    oc_pair_image_l Z W e.map e.inj e.full hz⟩

private theorem number_image {ω a z : M.Domain} (hw : M.IsOmega ω)
    (h : Sc_num_d I ω a z) : Sc_num_d J (e.map ω) (e.map a) (e.map z) := by
  obtain ⟨n,F,k,G,c,program,rows,seq,num⟩ := h
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have pg := (image_sfm_l e.map e.inj e.full Z W hw hw').mp program.2.1
  have gn := image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W))
    e.map e.inj e.full rows.1
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have moved : Sc_rows_d J (e.map ω) (e.map n) (e.map F) (e.map G) := by
    refine ⟨gn,fun x y => ?_⟩
    constructor
    · intro xy
      obtain ⟨i,z₀,gz,rfl,rfl⟩ := (image_entries_l e.map e.full rows.1.1.1 x y).mp xy
      obtain ⟨hi,q,iq,qz⟩ := (rows.2 i z₀).mp gz
      exact ⟨e.mem.mpr hi,e.map q,(edge _ _ _).mp iq,number_node_image Z W e qz⟩
    · rintro ⟨xn,c',xc,np⟩
      obtain ⟨i,hi,rfl⟩ := (e.full n x).mp xn
      obtain ⟨i',q,iq,ii,rfl⟩ := (image_entries_l e.map e.full program.2.1.2.1.2.1.1 _ _).mp xc
      have same := e.inj ii
      subst i'
      obtain ⟨z₀,_,gz⟩ := rows.1.2.2 i hi
      obtain ⟨_,q',iq',qz⟩ := (rows.2 i z₀).mp gz
      have sameq := program.2.1.2.1.2.1.2 i q q' iq iq'
      subst q'
      have eq := sc_node_unique_l J W np (number_node_image Z W e qz)
      rw [eq]
      exact (edge _ _ _).mp gz
  exact ⟨e.map n,e.map F,e.map k,e.map G,e.map c,
    ⟨image_kpair_l e.map e.full program.1,pg,e.mem.mpr program.2.2⟩,moved,
    oc_seq_image_l Z W e.map e.inj e.full hw seq,oc_pair_image_l Z W e.map e.inj e.full num⟩

private theorem decoded_truth_image {ω c X R a f : M.Domain} (hw : M.IsOmega ω)
    (model : Smdl_d I c X R) (decoded : ∃ n F k, Sformula_d I ω a n F k)
    (fn : M.IsSetFunctionFromTo I f ω X) :
    Satisfies_d I ω c a f ↔ Satisfies_d J (e.map ω) (e.map c) (e.map a) (e.map f) := by
  obtain ⟨n,F,k,program⟩ := decoded
  obtain ⟨E,space,_⟩ := senv_space_l I Z ω model.2.1
  have model' := image_smdl_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP W) model
  obtain ⟨D,space',_⟩ := senv_space_l J W (e.map ω) model'.2.1
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have pg := (image_sfm_l e.map e.inj e.full Z W hw hw').mp program.2.1
  have program' : Sformula_d J (e.map ω) (e.map a) (e.map n) (e.map F) (e.map k) :=
    ⟨image_kpair_l e.map e.full program.1,pg,e.mem.mpr program.2.2⟩
  exact (satisfies_decode_l I Z.1 model program space).trans
    ((image_ssat_l e.map e.inj e.full Z W hw hw' program.2.1 program.2.2 space space'
      ((space f).mpr fn)).trans (satisfies_decode_l J W.1 model' program' space').symm)

private theorem fill_image {ω X u₀ n s f : M.Domain}
    (hs : M.IsSetFunctionFromTo I s n X) (ff : M.IsSetFunctionFromTo I f ω X)
    (fill : Senv_fill_d I ω u₀ n s f) :
    Senv_fill_d J (e.map ω) (e.map u₀) (e.map n) (e.map s) (e.map f) := by
  have ff' := image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full ff
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  refine ⟨ff'.1.1,fun i x => ?_⟩
  constructor
  · intro ix
    obtain ⟨i₀,x₀,ix₀,rfl,rfl⟩ := (image_entries_l e.map e.full ff.1.1 _ _).mp ix
    obtain ⟨hi,h⟩ := (fill.2 i₀ x₀).mp ix₀
    exact ⟨e.mem.mpr hi,h.imp (fun ⟨hin,ixs⟩ => ⟨e.mem.mpr hin,(edge _ _ _).mp ixs⟩)
      (fun ⟨hin,eq⟩ => ⟨fun hin' => hin (e.mem.mp hin'),congrArg e.map eq⟩)⟩
  · rintro ⟨iw,⟨in',ix⟩ | ⟨in',rfl⟩⟩
    · obtain ⟨i₀,x₀,ix₀,rfl,rfl⟩ := (image_entries_l e.map e.full hs.1.1 _ _).mp ix
      exact (edge _ _ _).mp ((fill.2 _ _).mpr ⟨e.mem.mp iw,.inl ⟨e.mem.mp in',ix₀⟩⟩)
    · obtain ⟨j,jw,rfl⟩ := (e.full ω i).mp iw
      exact (edge _ _ _).mp ((fill.2 _ _).mpr ⟨jw,.inr ⟨fun jn => in' (e.mem.mpr jn),rfl⟩⟩)

private theorem local_formula_image {ω X u₀ a i s n : M.Domain} (hw : M.IsOmega ω)
    (hu : M.mem u₀ X) (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo I s n X)
    (decoded : ∃ m F k, Sformula_d I ω a m F k) {x : M.Domain} (hx : M.mem x X) :
    Ssk_mem_d I ω X u₀ a i s x ↔
      Ssk_mem_d J (e.map ω) (e.map X) (e.map u₀) (e.map a) (e.map i) (e.map s) (e.map x) := by
  obtain ⟨c,R,model,read⟩ := smdl_membership_l I Z ⟨u₀,hu⟩
  have mm : Smem_d I c X R := ⟨model,read⟩
  have mm' := image_smem_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP W) mm
  obtain ⟨f,fill,ff⟩ := senv_fill_exists_l I Z hs hu
  obtain ⟨g,upd,fg⟩ := senv_update_exists_l I Z ff hi hx
  have hs' := image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full hs
  have fill' := fill_image Z W e hs ff fill
  have upd' := image_update_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP W) ff hi hx upd
  exact (ssk_mem_decode_l I Z.1 mm).trans ((and_iff_right hx).trans
    ((ssk_wit_decode_l I Z.1 hn hs fill upd).trans
      ((decoded_truth_image Z W e hw model decoded fg).trans
        ((ssk_wit_decode_l J W.1 (e.mem.mpr hn) hs' fill' upd').symm.trans
          ((and_iff_right (e.mem.mpr hx)).symm.trans (ssk_mem_decode_l J W.1 mm').symm)))))

/-- Only the rank selected by the source decoding of this ordinal code
needs to agree. This is deliberately not inferred from fullness. -/
def SameCodeRank (q : M.Domain) : Prop :=
  ∀ {θ z p t F X}, Oc_pair_d I θ z t → Oc_pair_d I t p q → Od_code_d I θ z p F →
    V_d I θ X → V_d J (e.map θ) (e.map X)

private theorem od_code_image {θ z p F : M.Domain}
    (source : Od_code_d I θ z p F)
    (rank : ∀ X, V_d I θ X → V_d J (e.map θ) (e.map X)) :
    Od_code_d J (e.map θ) (e.map z) (e.map p) (e.map F) := by
  obtain ⟨ω,X,u₀,a,s,hw,hX,empty,hu,num,seq,localTrue,only⟩ := source
  have numeration := num
  obtain ⟨m,G,k,_,_,decoded,_⟩ := numeration
  obtain ⟨c,R,model,read⟩ := smdl_membership_l I Z ⟨u₀,hu⟩
  have mm : Smem_d I c X R := ⟨model,read⟩
  obtain ⟨fX,n,f,g,hn,hs,fill,update,truth⟩ := (ssk_mem_decode_l I Z.1 mm).mp localTrue
  obtain ⟨o,eo,ho⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o u₀ (fun y => iff_of_false (eo y) (empty y))
  have hi : M.mem u₀ ω := eq ▸ ho
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have loc {y} (hy : M.mem y X) := local_formula_image Z W e hw hu hi hn hs ⟨_,_,_,decoded⟩ hy
  refine ⟨e.map ω,e.map X,e.map u₀,e.map a,e.map s,hw',rank X hX,?_,e.mem.mpr hu,
    number_image Z W e hw num,oc_seq_image_l Z W e.map e.inj e.full hw seq,loc fX |>.mp localTrue,?_⟩
  · intro y hy
    obtain ⟨o,ho,rfl⟩ := (e.full u₀ y).mp hy
    exact empty o ho
  · intro y hy
    have ms' := image_smem_l e.map e.inj e.full (ZF.modelsKP Z) (ZF.modelsKP W) mm
    obtain ⟨x,hx,rfl⟩ := (e.full X y).mp ((ssk_mem_decode_l J W.1 ms').mp hy).1
    exact congrArg e.map (only x ((loc hx).mpr hy))

/-- A full map preserving the selected rank transports the same
internal `OneCode`; no generic invariance or elementarity is assumed. -/
theorem oneCode_image_at_rank {Γ E q A : M.Domain}
    (calibrated : SameCodeRank Z W e q) (h : OneCode Z Γ E q A) :
    OneCode W (e.map Γ) (e.map E) (e.map q) (e.map A) := by
  obtain ⟨p,params,F,⟨θ,z,l,t,code₁,code₂,data⟩,fn,value⟩ := h
  have moved := od_code_image Z W e data (fun V hV => calibrated code₁ code₂ data hV)
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  exact ⟨e.map p,image_kpair_l e.map e.full params,e.map F,
    ⟨e.map θ,e.map z,e.map l,e.map t,
      oc_pair_image_l Z W e.map e.inj e.full code₁,oc_pair_image_l Z W e.map e.inj e.full code₂,moved⟩,
    KP.kp_function_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e.map e.inj e.full fn,
    (edge _ _ _).mp value⟩

/-- Any target answer for that calibrated code is literally the image
of the source answer, so membership of represented inputs agrees. -/
theorem query_iff_at_rank {Γ E q A x : M.Domain}
    (calibrated : SameCodeRank Z W e q) (h : OneCode Z Γ E q A) :
    Query Z Γ E q x ↔ Query W (e.map Γ) (e.map E) (e.map q) (e.map x) := by
  have moved := oneCode_image_at_rank Z W e calibrated h
  constructor
  · rintro ⟨B,hB,hx⟩
    exact ⟨e.map A,moved,e.mem.mpr (code_unique Z hB h ▸ hx)⟩
  · rintro ⟨B,hB,hx⟩
    exact ⟨A,h,e.mem.mp (code_unique W hB moved ▸ hx)⟩

/-- A full map cannot preserve an actual cumulative limit rank above
checked ω if the target contains a real outside the image. In
particular, the rank calibration is not automatic for a forcing
extension just because the old ordinal and parameter have checks. -/
theorem rank_agreement_no_new_reals {ω θ X : M.Domain}
    (above : M.mem ω θ) (lim : N.IsLimitOrdinal (e.map θ))
    (rank : V_d J (e.map θ) (e.map X))
    {r : N.Domain} (real : Fn0_d (e.map ω) (e.map ω) r) :
    ∃ y, e.map y = r := by
  let hZF := W
  let w := e.map ω
  have win := ZF.v_ordinal_mem_l J W rank (e.mem.mpr above)
  obtainₛ P,prod := ⟪w × w⟫ using J
  have pin := ZF.v_product_mem_l J W rank lim win win prod
  have sub : N.MemberSubset r P := by
    intro p hp
    obtain ⟨x,hx,y,hy,pair⟩ := real.1 p hp
    exact (prod p).mpr ⟨x,hx,y,hy,pair⟩
  obtain ⟨y,_,eq⟩ := (e.full X r).mp (v_subset_mem_l J rank pin sub)
  exact ⟨y,eq⟩

#print axioms oneCode_image_at_rank
#print axioms query_iff_at_rank
#print axioms rank_agreement_no_new_reals

end UltimateL.Intro.WeakCollapse
