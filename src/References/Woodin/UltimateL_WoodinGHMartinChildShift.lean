import UltimateL_WoodinGHMartinChildTails

/-! Claim 3's h_u is an actual set bijection of the old and new child
alphabets. A strict shrinking moves *every* allowed digit strictly up.
Mere cofinite sets do not have this last property. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w A B a b : M.Domain} (hw : M.IsOmega w)
    (aw : M.mem a w) (bw : M.mem b w)
    (left : ∀ x, M.mem x A ↔ M.mem x w ∧ M.MemberSubset a x)
    (right : ∀ y, M.mem y B ↔ M.mem y w ∧ M.MemberSubset b y) (sub : M.MemberSubset B A)

include Z hw in
private theorem ms_tail_index {c x : M.Domain} (cw : M.mem c w) (xw : M.mem x w)
    (cx : M.MemberSubset c x) : ∃ j, M.mem j w ∧ M.IsOrdinalAddition J x c j := by
  let ow := hw.isOrdinal K
  rcases ow.compare_eq_l Z.1 cw xw with eq|strict|bad
  · obtain ⟨z,zero,zw⟩ := hw.1.1
    exact ⟨z,zw,(ZF.ordinalAddition_zero_iff Z J zero).mpr eq.symm⟩
  · obtain ⟨j,add,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J (ow.mem cw) (ow.mem xw) strict
    have jo : M.IsOrdinal j := add.elim fun _ h => h.1.1.1
    exact ⟨j,(ZF.ordinalAddition_right_eq_or_mem Z J (ow.mem cw) jo add).elim
      (fun eq => eq.symm ▸ xw) (fun jx => ow.transitive x xw j jx),add⟩
  · exact (KP.mem_irrefl_d K _ (cx _ bad)).elim

include Z hw in
private theorem ms_tail_value {c j : M.Domain} (cw : M.mem c w) (jw : M.mem j w) :
    ∃ x, M.mem x w ∧ M.MemberSubset c x ∧ M.IsOrdinalAddition J x c j := by
  let ow := hw.isOrdinal K
  obtain ⟨x,cd,_⟩ := ZF.ordinalAddition_existsUnique Z J c (ow.mem jw)
  have xw := ZF.ordinalAddition_mem_omega Z J hw cw jw cd
  exact ⟨x,xw,(ZF.ordinalAddition_left_eq_or_mem Z J (ow.mem jw) cd).elim
    (fun eq => eq ▸ fun _ => id) (fun cx => (ow.mem xw).transitive.memberSubset cx),cd⟩

structure GhMSChildShift (A B h : M.Domain) : Prop where
  bijection : M.IsSetBijectionFromTo J h A B
  ordered : ∀ x y t u, Rd_entry_d x t h → Rd_entry_d y u h → (M.mem x y ↔ M.mem t u)
  fixed : A=B → ∀ x t, Rd_entry_d x t h → x=t
  strict : A≠B → ∀ x t, Rd_entry_d x t h → M.mem x t

include Z hw aw bw left right sub in
private theorem ms_tail_translate : ∃ h, GhMSChildShift Z A B h := by
  let ow := hw.isOrdinal K
  have ab : M.MemberSubset a b := ((left b).mp (sub b ((right b).mpr ⟨bw,fun _ => id⟩))).2
  obtainₛ (point) h,fn,rd := ⟪x ∈ A ↦ y ∈ B | ∃ j ∈ w, ordAdd(x,a,j) ∧ ordAdd(y,b,j)⟫ using J
  case value =>
    intro x xA
    obtain ⟨xw,ax⟩ := (left x).mp xA
    obtain ⟨j,jw,aj⟩ := ms_tail_index Z hw aw xw ax
    obtain ⟨y,yw,by',bj⟩ := ms_tail_value Z hw bw jw
    refine ⟨y,(right y).mpr ⟨yw,by'⟩,⟨j,jw,aj,bj⟩,?_⟩
    rintro y' ⟨j',jw',aj',bj'⟩
    obtain rfl := ZF.ordinalAddition_right_injective Z J (ow.mem aw) (ow.mem jw) (ow.mem jw') aj aj'
    obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J b (ow.mem jw)
    exact (uniq _ bj).trans (uniq _ bj').symm
  have inj : M.IsSetInjectionFromTo J h A B := by
    refine ⟨fn,?_⟩
    intro x y v xv yv
    obtain ⟨_,j,jw,aj,bj⟩ := (rd _ _).mp xv
    obtain ⟨_,l,lw,al,bl⟩ := (rd _ _).mp yv
    obtain rfl := ZF.ordinalAddition_right_injective Z J (ow.mem bw) (ow.mem jw) (ow.mem lw) bj bl
    obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J a (ow.mem jw)
    exact (uniq _ aj).trans (uniq _ al).symm
  have surj : M.IsSetSurjectiveOnto J h A B := by
    intro y yB
    obtain ⟨yw,by'⟩ := (right y).mp yB
    obtain ⟨j,jw,bj⟩ := ms_tail_index Z hw bw yw by'
    obtain ⟨x,xw,ax,aj⟩ := ms_tail_value Z hw aw jw
    have xA := (left x).mpr ⟨xw,ax⟩
    exact ⟨x,xA,(rd x y).mpr ⟨xA,j,jw,aj,bj⟩⟩
  refine ⟨h,⟨inj,surj⟩,?_,?_,?_⟩
  · intro x y t u xt yu
    obtain ⟨_,j,jw,aj,bj⟩ := (rd _ _).mp xt
    obtain ⟨_,l,lw,al,bl⟩ := (rd _ _).mp yu
    exact (ZF.ordinalAddition_values_mem_iff Z J (ow.mem aw) (ow.mem jw) (ow.mem lw) aj al).trans
      (ZF.ordinalAddition_values_mem_iff Z J (ow.mem bw) (ow.mem jw) (ow.mem lw) bj bl).symm
  · intro eq x y xy
    have ba := ((right a).mp (eq ▸ (left a).mpr ⟨aw,fun _ => id⟩)).2
    have same := Z.1.eq_of_same_members a b fun d => ⟨ab d,ba d⟩
    obtain ⟨_,j,jw,aj,bj⟩ := (rd _ _).mp xy
    obtain ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique Z J b (ow.mem jw)
    exact (uniq _ (same ▸ aj)).trans (uniq _ bj).symm
  · intro ne x y xy
    have alt : M.mem a b := by
      rcases ow.compare_eq_l Z.1 aw bw with eq|lt|lt
      · exact (ne (Z.1.eq_of_same_members A B (fun d => (left d).trans (eq.symm ▸ (right d).symm)))).elim
      · exact lt
      · exact (KP.mem_irrefl_d K _ (ab _ lt)).elim
    obtain ⟨_,j,jw,aj,bj⟩ := (rd _ _).mp xy
    obtain ⟨x',ja,_⟩ := ZF.ordinalAddition_existsUnique Z J j (ow.mem aw)
    obtain ⟨y',jb,_⟩ := ZF.ordinalAddition_existsUnique Z J j (ow.mem bw)
    have ex := Structure.natural_add_comm Z J hw aw jw aj ja
    have ey := Structure.natural_add_comm Z J hw bw jw bj jb
    exact ex.symm ▸ ey.symm ▸ (ZF.ordinalAddition_values_mem_iff Z J (ow.mem jw) (ow.mem aw) (ow.mem bw) ja jb).mpr alt

include Z hw in
/-- The map h_u of Claim 3, directly for the two actual numbered
domains. The stage relation is inclusion of old into new. Thus the
higher-stage unused alphabet maps *into* the lower-stage one, and h_u
is a bijection in the opposite direction. -/
theorem gh_martin_numbered_child_shift {I e n m s k l D D' : M.Domain}
    (idx : Fseq_space_d J w w I) (addr : M.IsSetInjectionFromTo J e I w)
    (mono : GhMSNumberMonotone (M:=M) w e)
    (nw : M.mem n w) (mw : M.mem m w) (mn : M.SuccessorOf m n) (sf : Fn0_d n w s)
    (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (dom : ∀ t, M.mem t D ↔ M.mem t I ∧ ∃ j, M.mem j k ∧ Rd_entry_d t j e)
    (dom' : ∀ t, M.mem t D' ↔ M.mem t I ∧ ∃ j, M.mem j l ∧ Rd_entry_d t j e) :
    ∃ C C' h, GhMartinChildAlphabet (M:=M) w D n m s C ∧ GhMartinChildAlphabet (M:=M) w D' n m s C' ∧
      GhMSChildShift Z C C' h := by
  obtain ⟨C,a,ca,aw,left⟩ := gh_martin_numbered_child_tail Z hw idx addr mono nw mw mn sf kw dom
  obtain ⟨C',b,cb,bw,right⟩ := gh_martin_numbered_child_tail Z hw idx addr mono nw mw mn sf lw dom'
  have sub : M.MemberSubset C' C := by
    intro d dc
    obtain ⟨dw,missing⟩ := (cb d).mp dc
    refine (ca d).mpr ⟨dw,?_⟩
    rintro ⟨t,td,spec⟩
    obtain ⟨tI,j,jk,tj⟩ := (dom t).mp td
    exact missing ⟨t,(dom' t).mpr ⟨tI,j,kl j jk,tj⟩,spec⟩
  obtain ⟨h,pr⟩ := ms_tail_translate Z hw aw bw left right sub
  exact ⟨C,C',h,ca,cb,pr⟩

#print axioms gh_martin_numbered_child_shift
end UltimateL.Intro.RankMarker
