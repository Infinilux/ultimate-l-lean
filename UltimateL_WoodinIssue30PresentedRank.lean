import UltimateL_WoodinIssue30ChartImage
/-!
# Issue 30: two distinct downward absoluteness statements

A presented ordinal cut descends with its index, not a preselected
new label. A preselected old real label descends with its occurrence,
not a preselected potentially uncountable index. These two statements
must not be interchanged.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30AtRank / issue30AtRank_m (w S h ξ z) in M using Z :=
  ⟪∃ A R F a, Issue30Chart(S,w,h,A,R,F) ∧ Issue30Index(A,R,ξ,a) ∧ entry_sat_l(a,z,F)⟫

theorem issue30_rank_real {w S h ξ z : M.Domain} (hit : Issue30AtRank Z w S h ξ z) :
    Structure.IsSetFunctionFromTo I z w w := by
  obtain ⟨_,_,_,_,chart,_,label⟩ := hit
  exact chart.1.2.2.2.2.2.2.2.2 _ _ label

theorem issue30_rank_unique {w L S h ξ z y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (fh : Structure.IsSetFunctionFromTo I h w w)
    (safe : Issue30Fence (M:=M) w S L)
    (one : Issue30AtRank Z w S h ξ z) (two : Issue30AtRank Z w S h ξ y) : z = y := by
  obtain ⟨A,R,F,a,left,pos,lz⟩ := one
  obtain ⟨B,T,D,b,right,other,ry⟩ := two
  have aw := left.1.1 a ((left.1.2.2.2.2.2.2.2.1 a).mpr ⟨z,lz⟩)
  have bw := right.1.1 b ((right.1.2.2.2.2.2.2.2.1 b).mpr ⟨y,ry⟩)
  have fz := left.1.2.2.2.2.2.2.2.2 a z lz
  have fy := right.1.2.2.2.2.2.2.2.2 b y ry
  have digits d (dw : M.mem d w) i j (di : Entry_d M d i z) (dj : Entry_d M d j y) :=
    issue30_no_digit_clash Z hw space fh (safe a aw b bw d dw)
      left right pos other lz ry dw di dj
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fz.1.1 fy.1.1
  intro d i
  constructor
  · intro di
    have dw := fz.input_mem_of_pairMember di
    obtain ⟨j,_,dj⟩ := fy.2.2 d dw
    exact (digits d dw i j di dj).symm ▸ dj
  · intro di
    have dw := fy.input_mem_of_pairMember di
    obtain ⟨j,_,dj⟩ := fz.2.2 d dw
    exact digits d dw j i dj di ▸ dj

section
variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)

theorem issue30_rank_image {w S h ξ z : M.Domain} (fh : Structure.IsSetFunction I h)
    (hit : Issue30AtRank Z w S h ξ z) :
    Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) (k.map z) := by
  obtain ⟨_,_,_,_,chart,pos,label⟩ := hit
  exact ⟨_,_,_,_,issue30_chart_image Z ZN k fh chart,issue30_index_image Z ZN k pos,
    (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp label⟩

variable {w L S h : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (dc : Dc_d I w) (typed : Issue30Typed Z w S) (closed : Issue30Closed (M:=M) w S)
  (fh : Structure.IsSetFunctionFromTo I h w w)
include hw space dc typed closed fh

theorem issue30_old_label_down {z a : M.Domain} (fz : Structure.IsSetFunctionFromTo I z w w)
    {A R F : N.Domain} (chart : Issue30Chart ZN (k.map S) (k.map w) (k.map h) A R F)
    (label : Entry_d N (k.map a) (k.map z) F) :
    ∃ B T D, Issue30Chart Z S w h B T D ∧ Entry_d M a z D := by
  have aw := k.mem.mp (chart.1.1 _ ((chart.1.2.2.2.2.2.2.2.1 _).mpr ⟨_,label⟩))
  have fh' := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) k.map k.inj k.full fh
  have fz' := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) k.map k.inj k.full fz
  have high : Issue30Evidence ZN (k.map w) (k.map S) (k.map h) (k.map a)
      (k.map w) (k.map w) (k.map z) :=
    ⟨⟨A,R,F,k.map z,_,_,chart,label,fun i j l ij il => fz'.1.2 i j l ij il,fh',fh',
      fun bad => (KP.mem_irrefl_d (ZF.modelsKP Z) w (k.mem.mp bad)).elim⟩⟩
  obtain ⟨B,T,D,y,_,_,old,ay,bits,_⟩ :=
    (issue30_witness_down Z ZN k hw space dc typed closed fh aw high).exists_chart
  have fy := old.1.2.2.2.2.2.2.2.2 _ _ ay
  have eq : y = z := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fy.1.1 fz.1.1
    intro i j
    constructor
    · intro ij
      obtain ⟨l,_,il⟩ := fz.2.2 i (fy.input_mem_of_pairMember ij)
      exact (bits _ _ _ ij il).symm ▸ il
    · intro ij
      obtain ⟨l,_,il⟩ := fy.2.2 i (fz.input_mem_of_pairMember ij)
      exact bits _ _ _ il ij ▸ il
  exact ⟨B,T,D,old,eq ▸ ay⟩

theorem issue30_presented_rank_down {B T D b ξ : M.Domain} (frame : Issue30Frame Z w B T D)
    (index : Issue30Index Z B T ξ b)
    {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y) :
    ∃ z, Issue30AtRank Z w S h ξ z := by
  obtain ⟨A,R,F,i,chart,pos,iy⟩ := upper
  have iw := chart.1.1 _ ((chart.1.2.2.2.2.2.2.2.1 _).mpr ⟨_,iy⟩)
  obtain ⟨a,aw,rfl⟩ := (k.full _ _).mp iw
  obtain ⟨U,V,fu,fv,align⟩ := issue30_make_alignment ZN chart.1
    (issue30_frame_image Z ZN k frame) pos (issue30_index_image Z ZN k index)
  obtain ⟨e,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have hit : Issue30Evidence ZN (k.map w) (k.map S) (k.map h) (k.map a)
      (k.map b) (k.map T) (k.map e) := by
    refine ⟨⟨A,R,F,y,U,V,chart,iy,?_,fu,fv,fun _ => align⟩⟩
    rintro _ _ _ _ ⟨p,_,pe⟩
    obtain ⟨l,le,_⟩ := (k.full e p).mp pe
    exact (empty l le).elim
  obtain ⟨A₀,R₀,F₀,z,U₀,V₀,old,az,_,fu₀,fv₀,ok⟩ :=
    (issue30_witness_down Z ZN k hw space dc typed closed fh aw hit).exists_chart
  have bw : M.mem b w := by
    obtain ⟨_,_,_,_,fn,top,_⟩ := index
    exact frame.1 _ (fn.output_mem_of_pairMember top)
  have aa := (old.1.2.2.2.2.2.2.2.1 a).mpr ⟨z,az⟩
  exact ⟨z,A₀,R₀,F₀,a,old,issue30_index_via_alignment Z old.1 frame aa index fu₀ fv₀ (ok bw),az⟩
end

#print axioms issue30_rank_unique
#print axioms issue30_rank_image
#print axioms issue30_old_label_down
#print axioms issue30_presented_rank_down
end UltimateL.Intro.WeakCollapse
