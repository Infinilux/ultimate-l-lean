import UltimateL_WoodinGHSConstructiblePlay
import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.Filter.Extension

/-! The cone ultrafilter on the actual L[S,x] degrees of reals,
with internal countable completeness. Countable choice is used only
to choose real cone bases; the resulting common cone uses one real. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhSMeasureEq / ghSMeasureEq_m (i j) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

private set_predicate GhSFlatDigit / ghSFlatDigit_m (P F k a) in M using J :=
  ⟪∃ i j y, Np_d(P,i,j,k) ∧ rd_entry0_sat_l(i,y,F) ∧ rd_entry0_sat_l(j,a,y)⟫

private theorem s_flatten {w R P F : M.Domain} (real : Baire_d J w R)
    (np : Npair_d J w P) (ff : Fn0_d w R F) :
    ∃ a, M.IsSetFunctionFromTo J a w w ∧ ∀ i y, Rd_entry_d i y F →
      ∀ j, M.mem j w → ∀ d, M.mem d w →
        (Rd_entry_d j d y ↔ ∃ k, M.mem k w ∧ Np_d J P i j k ∧ Rd_entry_d k d a) := by
  have yf {i y} (iy : Rd_entry_d i y F) := (real.2 y).mp (ff.bound_l iy).2
  obtainₛ a,af,read := ⟪k ∈ w ↦ d ∈ w | GhSFlatDigit(P,F,k,d)⟫ using J
  case total =>
    intro k kw
    obtain ⟨i,j,iw,jw,p⟩ := np_surj_l J np kw
    obtain ⟨y,_,iy⟩ := ff.2.1 i iw
    obtain ⟨d,_,jd⟩ := (yf iy).2.2 j jw
    exact ⟨d,i,j,y,p,iy,jd⟩
  case unique =>
    rintro k _ a b ⟨i,j,y,p,iy,ja⟩ ⟨i',j',y',p',iy',jb⟩
    obtain ⟨rfl,rfl⟩ := np_injective_l J np p p'
    obtain rfl := (fn0_function_l K ff).1.2 i y y' iy iy'
    exact (yf iy).1.2 j a b ja jb
  case bound =>
    rintro _ _ _ ⟨i,j,y,_,iy,jd⟩
    exact (yf iy).output_mem_of_pairMember jd
  refine ⟨a,af,fun i y iy j jw d _ => ⟨?_,?_⟩⟩
  · intro jd
    obtain ⟨k,kw,p⟩ := np_total_l J np (ff.bound_l iy).1 jw
    exact ⟨k,kw,p,(read k d).mpr ⟨kw,i,j,y,p,iy,jd⟩⟩
  · rintro ⟨k,_,p,kd⟩
    obtain ⟨_,i',j',y',p',iy',jd⟩ := (read k d).mp kd
    obtain ⟨rfl,rfl⟩ := np_injective_l J np p p'
    exact (fn0_function_l K ff).1.2 i y' y iy' iy ▸ jd

set_option maxHeartbeats 1200000 in
theorem gh_s_sequence_upper {w R S F : M.Domain} (real : Baire_d J w R)
    (ff : Fn0_d w R F) :
    ∃ a, M.mem a R ∧ ∀ i y, Rd_entry_d i y F → GhSIn S a y := by
  obtain ⟨B,base⟩ := seed_exists Z S S
  let W₀ := relativeModel Z B
  let W := la_model_zf_l B Z base.transitive
  let j := la_inner_l Z base.transitive
  let e : FullMap W₀ M := ⟨Subtype.val,j.inj,j.full⟩
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  obtain ⟨ω,hw⟩ := ZF.exists_omega W
  have eq : ω.val = w := KP.kp_omega_image_eq_l k K e.map e.inj e.full hw real.1
  have real' : Baire_d J ω.val R := eq.symm ▸ real
  have ff' : Fn0_d ω.val R F := eq.symm ▸ ff
  obtain ⟨P,np⟩ := npair_exists_l I W hw
  obtain ⟨X,px,bx⟩ := np
  have np' : Npair_d J ω.val P.val := ⟨X.val,image_product_l
    (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full px,
    KP.kp_bijection_image_l k K e.map e.inj e.full bx⟩
  obtain ⟨a,aFn,law⟩ := s_flatten Z real' np' ff'
  refine ⟨a,(real'.2 a).mpr aFn,?_⟩
  intro i y iy
  obtain ⟨iw,yr⟩ := ff'.bound_l iy
  obtain ⟨u,uw,rfl⟩ := (e.full ω i).mp iw
  obtainₛ (point) E,ef,read := ⟪j ∈ ω ↦ n ∈ ω | Np_d(P,u,j,n)⟫ using I
  case value =>
    intro j jw
    obtain ⟨n,nw,p⟩ := np_total_l I (show Npair_d I ω P from ⟨X,px,bx⟩) uw jw
    exact ⟨n,nw,p,fun m q => np_unique_l I (show Npair_d I ω P from ⟨X,px,bx⟩) p q⟩
  have ef' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ef
  have row v n (vn : Rd_entry_d v n E.val) : Np_d J P.val u.val v n := by
    obtain ⟨v',n',edge,rfl,rfl⟩ := (image_entries_l e.map e.full ef.1.1 v n).mp vn
    obtain ⟨q,p,qn⟩ := ((read v' n').mp edge).2
    exact ⟨q.val,image_kpair_l e.map e.full p,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 q n' P).mp qn⟩
  have yf := (real'.2 y).mp yr
  have split : Re_d J E.val a y := restrict_by (Z:=Z) ef' aFn yf (by
    intro v n d vn vd
    obtain ⟨m,_mw,pm,md⟩ := (law u.val y iy v (yf.input_mem_of_pairMember vd) d
      (yf.output_mem_of_pairMember vd)).mp vd
    exact (np_unique_l J np' pm (row v n vn)) ▸ md)
  exact gh_s_subsequence Z base real'.1 E.property ef' aFn split

private theorem s_pair_upper {w R S x y : M.Domain} (real : Baire_d J w R)
    (xr : M.mem x R) (yr : M.mem y R) :
    ∃ a, M.mem a R ∧ GhSIn S a x ∧ GhSIn S a y := by
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨p,su,pw⟩ := real.1.1.2 o ow
  have ne : p ≠ o := fun h => zero o (h ▸ su.predecessor_mem)
  obtainₛ (point) F,ff,h := ⟪i ∈ w ↦ r ∈ R |
    (GhSMeasureEq(i,o) ∧ GhSMeasureEq(r,x)) ∨ (¬ GhSMeasureEq(i,o) ∧ GhSMeasureEq(r,y))⟫ using J
  case value =>
    intro i _
    by_cases eq : i = o
    · exact ⟨x,xr,.inl ⟨eq,rfl⟩,fun _ t => Eq.symm (t.resolve_right (fun v => v.1 eq)).2⟩
    · exact ⟨y,yr,.inr ⟨eq,rfl⟩,fun _ t => Eq.symm (t.resolve_left (fun v => eq v.1)).2⟩
  obtain ⟨a,ar,up⟩ := gh_s_sequence_upper Z (S:=S) real (fn0_of_function_l K ff)
  exact ⟨a,ar,up o x ((h o x).mpr ⟨ow,.inl ⟨rfl,rfl⟩⟩),
    up p y ((h p y).mpr ⟨pw,.inr ⟨ne,rfl⟩⟩)⟩

theorem gh_s_cone_maximal {w R S D U : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (deg : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U) :
    Maximal_d (ℳ:=M) D U := by
  have filt : IsFilter_d (ℳ:=M) D U := by
    refine ⟨fun A h => ((mu A).mp h).1,?_,?_,?_⟩
    · obtain ⟨c,cr,_⟩ := gh_s_degree_dichotomy Z real ad deg (A:=D)
      exact (mu D).mpr ⟨fun _ h => h,c,cr,fun _ xd _ => xd⟩
    · intro A B au ab bd
      obtain ⟨_,c,cr,hit⟩ := (mu A).mp au
      exact (mu B).mpr ⟨bd,c,cr,fun X xd cx => ab X (hit X xd cx)⟩
    · intro A B au bu
      obtain ⟨asub,c,cr,ca⟩ := (mu A).mp au
      obtain ⟨_,d,dr,db⟩ := (mu B).mp bu
      obtain ⟨a,ar,ac,ab⟩ := s_pair_upper Z (S:=S) real cr dr
      obtainₛ C,cut := ⟪X ∈ A | X ∈ B⟫
      refine ⟨C,(mu C).mpr ⟨fun X xc => asub X ((cut X).mp xc).1,a,ar,?_⟩,
        fun X xc => ((cut X).mp xc).1,fun X xc => ((cut X).mp xc).2⟩
      intro X xd ax
      obtain ⟨y,yr,dx⟩ := (deg X).mp xd
      have ay := ((dx a).mp ax).2
      exact (cut X).mpr ⟨ca X xd ((dx c).mpr ⟨cr,gh_s_in_trans Z ac ay⟩),
        db X xd ((dx d).mpr ⟨dr,gh_s_in_trans Z ab ay⟩)⟩
  have proper : Proper_d (ℳ:=M) U := by
    intro A au
    obtain ⟨_,c,cr,hit⟩ := (mu A).mp au
    obtain ⟨X,hx⟩ := gh_s_degree_exists Z S R c
    exact ⟨X,hit X ((deg X).mpr ⟨c,cr,hx⟩) ((hx c).mpr ⟨cr,gh_s_in_refl Z S c⟩)⟩
  apply maximal_of_decides_d K filt proper
  intro A B asub diff
  obtain ⟨c,cr,b,law⟩ := gh_s_degree_dichotomy Z real ad deg (A:=A)
  by_cases yes : b
  · exact .inl ((mu A).mpr ⟨asub,c,cr,fun X xd cx => (law X xd cx).mpr yes⟩)
  · exact .inr ((mu B).mpr ⟨fun X xb => ((diff X).mp xb).1,c,cr,
      fun X xd cx => (diff X).mpr ⟨xd,fun xa => yes ((law X xd cx).mp xa)⟩⟩)

theorem gh_s_cone_complete {w R S D U : M.Domain} (real : Baire_d J w R)
    (rcc : Rcc_d J w R) (deg : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U) :
    FilterZF.Cc_d (M:=M) w D U := by
  intro F ff
  obtainₛ W,un := ⟪w ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,c ∈ W | ∃ A, rd_entry0_sat_l(i,A,F) ∧ GhSBase(D,c,A)⟫ using J
  have total i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d i c T := by
    obtain ⟨A,au,ia⟩ := ff.2.1 i iw
    obtain ⟨_,c,cr,hit⟩ := (mu A).mp au
    exact ⟨c,cr,(read i c).mpr ⟨(un i).mpr (.inl iw),(un c).mpr (.inr cr),A,ia,hit⟩⟩
  obtain ⟨f,gf,pick⟩ := rcc w T (fun _ => id) total
  have fn := fn0_of_function_l K gf
  obtain ⟨a,ar,up⟩ := gh_s_sequence_upper Z (S:=S) real fn
  obtain ⟨X,hx⟩ := gh_s_degree_exists Z S R a
  have xd := (deg X).mpr ⟨a,ar,hx⟩
  refine ⟨X,xd,?_⟩
  intro i A iw ia
  obtain ⟨c,cr,ic⟩ := fn.2.1 i iw
  obtain ⟨_,_,B,ib,hit⟩ := (read i c).mp (pick i c ic)
  obtain rfl := (fn0_function_l K ff).1.2 i A B ia ib
  exact hit X xd ((hx c).mpr ⟨cr,up i c ic⟩)

/-- Internal AD and countable choice for reals give the countably
complete ultrafilter on the actual S-constructibility degrees. -/
theorem gh_s_cone_ultrafilter {w R : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (rcc : Rcc_d J w R) (S : M.Domain) :
    ∃ D U, GhSDegrees S R D ∧ GhSCone (M:=M) R D U ∧ Maximal_d (ℳ:=M) D U ∧ FilterZF.Cc_d w D U := by
  obtain ⟨D,deg⟩ := gh_s_degrees_exists Z S R
  obtain ⟨U,mu⟩ := gh_s_cone_exists Z R D
  exact ⟨D,U,deg,mu,gh_s_cone_maximal Z real ad deg mu,gh_s_cone_complete Z real rcc deg mu⟩

#print axioms gh_s_sequence_upper
#print axioms gh_s_cone_maximal
#print axioms gh_s_cone_complete
#print axioms gh_s_cone_ultrafilter
end UltimateL.Intro.RankMarker
