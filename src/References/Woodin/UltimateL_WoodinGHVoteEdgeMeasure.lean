import UltimateL_WoodinGHVoteFragment
import UltimateL_WoodinGHPreorderDerivation
import UltimateL_WoodinGHSectionIncidence

/-! Two coordinates have identical votes for every fixed subset
of the alphabet, even though the coordinates differ almost everywhere.
Only the weak partition property for short assignments is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

variable {κ o m : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (weak : GhWeakPartition Z w κ)

include hw wk weak in
theorem gh_one_color (zero : ∀ i, ¬ M.mem i o) (one : M.SuccessorOf m o)
    (mw : M.mem m w) (B : M.Domain) :
    ∃ C, Oc_club_d κ C ∧ ∃ p : Prop, ∀ n T a, GhCorrect (M := M) w κ n T a →
      GhInside a C → ∀ j y, Rd_entry_d j y a → (M.mem y B ↔ p) := by
  have sub := (hw.isOrdinal K).transitive.memberSubset mw
  obtain ⟨S,_,law,order,_⟩ :=
    ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J (hw.isOrdinal K) sub
  obtain ⟨X,xs⟩ := gh_correct_space Z w κ m S
  obtainₛ E,read := ⟪b ∈ X | ∃ y ∈ B, rd_entry0_sat_l(o,y,b)⟫
  obtain ⟨C,hc,p,color⟩ := weak m S X w wk (ZF.exists_inclusionInjection Z J sub)
    order xs E (fun b be => ((read b).mp be).1)
  refine ⟨C,hc,p,?_⟩
  intro n T a good inside j y jy
  obtain ⟨t,tf,val⟩ := ZF.exists_constantFunction Z J (source := m) (good.1.bound_l jy).1
  have mono i k x z (_ : Rd_entry_d i x t) (_ : Rd_entry_d k z t)
      (ik : Rd_entry_d i k S) : Rd_entry_d x z T := by
    obtain ⟨_,km,h⟩ := (law i k).mp ik
    have ko := Z.1.eq_of_same_members k o (((one k).mp km).resolve_left (zero k))
    exact (zero i (ko ▸ h)).elim
  have fn := fn0_of_function_l K tf
  obtain ⟨b,comp,g,bc⟩ := gh_correct_reindex Z good fn mono inside
  have bx := (xs b).mpr g
  have oy := (comp.value_l fn good.1 ((val o j).mpr ⟨one.predecessor_mem,rfl⟩)).mpr jy
  refine Iff.trans ?_ (color b bx bc)
  refine ⟨fun yb => (read b).mpr ⟨bx,y,yb,oy⟩,?_⟩
  intro be
  obtain ⟨_,z,zb,oz⟩ := (read b).mp be
  exact (fn0_function_l K g.1).1.2 _ _ _ oz oy ▸ zb

def GhEdgeMeasure (w P n X U o m : M.Domain) : Prop :=
  M.mem n w ∧ Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ FilterZF.Cc_d w X U ∧
    (∃ A, M.mem A U ∧ ∀ d, M.mem d A → ∃ i j, M.mem i P ∧ M.mem j P ∧
      Rd_entry_d o i d ∧ Rd_entry_d m j d ∧ i ≠ j) ∧
    ∀ B A, M.mem A U → ∃ d, M.mem d A ∧ ∀ i j, Rd_entry_d o i d → Rd_entry_d m j d →
      (M.mem i B ↔ M.mem j B)

include hw wk reg weak in
set_option maxHeartbeats 1900000 in
theorem gh_edge_measure (le : M.MemberSubset κ P) :
    ∃ n X U o m, GhEdgeMeasure (M := M) w P n X U o m := by
  obtain ⟨o,zero,ow⟩ := hw.1.1
  obtain ⟨m,one,mw⟩ := hw.1.2 o ow
  obtain ⟨n,two,nw⟩ := hw.1.2 m mw
  have sub := (hw.isOrdinal K).transitive.memberSubset nw
  have on' := (hw.isOrdinal K).mem nw
  have mn := two.predecessor_mem
  have om := one.predecessor_mem
  have oz := on'.transitive m mn o om
  obtain ⟨T,_,law,order,_⟩ :=
    ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J (hw.isOrdinal K) sub
  obtain ⟨Y,ys⟩ := gh_correct_space Z w κ n T
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z J n P
  have yx : M.MemberSubset Y X := by
    intro d dy
    have h := ((ys d).mp dy).1
    refine ((rq_words_l Z).mpr space d).mpr ⟨?_,?_,?_⟩
    · intro p pd
      obtain ⟨a,an,b,bk,pair⟩ := h.1 p pd
      exact ⟨a,an,b,le b bk,pair⟩
    · intro i hi
      obtain ⟨j,jk,ij⟩ := h.2.1 i hi
      exact ⟨j,le j jk,ij⟩
    · intro i _ b _ c _ ib ic
      exact (fn0_function_l K h).1.2 i b c ib ic
  obtainₛ (point) f,ff,idf := ⟪a ∈ Y ↦ b ∈ X | GhEqual(a,b)⟫ using J
  case value => exact fun a ay => ⟨a,yx a ay,rfl,fun _ h => h⟩
  have small := ZF.exists_inclusionInjection Z J sub
  have rich := gh_small_correct_rich Z hw wk reg wk small order ys
  have part := gh_weak_all_colors Z hw wk reg weak wk small order ys
  obtain ⟨U,img,u,cc⟩ := gh_image_measure Z hw wk reg rich part (fn0_of_function_l K ff)
  refine ⟨n,X,U,o,m,nw,(rq_words_l Z).mpr space,u,gh_row_cc wk u cc,?_,?_⟩
  · have yu := (img Y).mpr ⟨yx,κ,oc_self_club_l reg.isLimitOrdinal,
      fun a ay _ b ab => ((idf a b).mp ab).2 ▸ ay⟩
    refine ⟨Y,yu,?_⟩
    intro d dy
    have g := (ys d).mp dy
    obtain ⟨i,ik,oi⟩ := g.1.2.1 o oz
    obtain ⟨j,jk,mj⟩ := g.1.2.1 m mn
    obtain ⟨z,zj,gap⟩ := g.2.1 m j mj
    have ij := (reg.isCardinal.1.mem jk).transitive z zj i
      (gap o i oi ((law o m).mpr ⟨oz,mn,om⟩))
    exact ⟨i,j,le i ik,le j jk,oi,mj,fun h => KP.mem_irrefl_d K j (h ▸ ij)⟩
  intro B A au
  obtain ⟨_,C,hc,h⟩ := (img A).mp au
  obtain ⟨D,hd,p,color⟩ := gh_one_color Z hw wk weak zero one mw B
  obtain ⟨V,hv,both⟩ := oc_inter_club_l J Z hw wk reg hc hd
  obtain ⟨d,dy,dv⟩ := rich V hv
  have hit := h d dy (dv.mono (fun i iv => ((both i).mp iv).1)) d ((idf d d).mpr ⟨dy,rfl⟩)
  have eq := color n T d ((ys d).mp dy) (dv.mono (fun i iv => ((both i).mp iv).2))
  exact ⟨d,hit,fun i j oi mj => (eq o i oi).trans (eq m j mj).symm⟩

#print axioms gh_one_color
#print axioms gh_edge_measure
end UltimateL.Intro.RankMarker
