import UltimateL_WoodinGHDelayedStrategy
import UltimateL_WoodinWadgeRealDC
import UltimateL_WoodinGHContinuous
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice

/-! Choose actual sequences of delayed Wadge maps using only countable
choice of reals. A map is selected by the existing one-real closed
graph code, and uniqueness of the decoded graph gives Replacement. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhDelayedGraphCode / ghDelayedGraphCode_m (v R T U V E d c f) in M :=
  ⟪∀ x ∈ R, ∀ y ∈ R, (Decodes(v,T,U,V,E,d,c,x,y,x) ↔ rd_entry0_sat_l(x,y,f))⟫

set_predicate GhDelayEmpty / ghDelayEmpty_m (tag) in M :=
  ⟪∀ u, ¬ u ∈ tag⟫

set_predicate GhSignedMap / ghSignedMap_m (w R A B tag f) in M using Z,Z.1,I :=
  ⟪GhOneDelay(w,R,f) ∧ ∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,f) →
    (GhDelayEmpty(tag) ↔ (x ∈ B ↔ y ∈ A))⟫

set_predicate GhSignedEdge / ghSignedEdge_m (w R P Q tag i f) in M using Z,Z.1,I :=
  ⟪∃ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) ∧ ∃ A ∈ P, ∃ B ∈ P,
    rd_entry0_sat_l(i,A,Q) ∧ rd_entry0_sat_l(j,B,Q) ∧ GhSignedMap(w,R,A,B,tag,f)⟫

set_option maxHeartbeats 1000000 in
/-- A whole actual table of delayed maps is obtained for either
signature; marker empty means membership preserving. No choice on
a family of real sets is used. -/
theorem gh_select_delayed_maps {w R P Q : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (cc : Rcc_d I w R) (desc : InternalWadgeDescent Z w R P Q)
    (tag : M.Domain) :
    ∃ Y F, M.IsFunctionSpace I Y R R ∧ M.IsSetFunctionFromTo I F w Y ∧
      ∀ i f, Rd_entry_d (M := M) i f F → GhSignedEdge Z w R P Q tag i f := by
  obtain ⟨b,basis⟩ := basis_exists Z real
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z I R R
  let v := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ W,union := ⟪w ∪ R⟫
  obtainₛ Choice,_cr,read := ⟪i,c ∈ W | ∃ f ∈ Y,
    GhDelayedGraphCode(v,R,T,U,V,E,d,c,f) ∧ GhSignedEdge(w,R,P,Q,tag,i,f)⟫ using I
  have tot i (iw : M.mem i w) : ∃ c, M.mem c R ∧ Rd_entry_d (M := M) i c Choice := by
    obtain ⟨j,ji,jw⟩ := real.1.1.2 i iw
    obtain ⟨A,ap,ia⟩ := desc.1.2.2 i iw
    obtain ⟨B,bp,jb⟩ := desc.1.2.2 j jw
    obtain ⟨f,slow,law⟩ := gh_signed_delayed_of_wadge_step Z real ad (desc.2 i j A B ji ia jb)
      (∀ u, ¬ M.mem u tag)
    have fw : b.w = w := basis.reals.1.eq_l Z.1 real.1
    have map : Map (M := M) w R f := by
      refine ⟨fn0_of_function_l K slow.1,?_⟩
      intro x xr y yr xy k kw
      obtain ⟨n,nk,nw⟩ := real.1.1.2 k kw
      exact ⟨k,kw,fun x' x'R y' y'R xy' near =>
        slow.2 k kw n nw nk x xr x' x'R y yr y' y'R xy xy' near k nk.predecessor_mem⟩
    have cont := (gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr (fw.symm ▸ map)
    obtain ⟨c,cR,code⟩ := continuous_baire_graph_real_code Z basis cont
    exact ⟨c,cR,(read i c).mpr ⟨(union i).mpr (.inl iw),(union c).mpr (.inr cR),
      f,(space f).mpr slow.1,(fun x xr y yr => code x xr y yr x xr),j,jw,ji,A,ap,B,bp,ia,jb,slow,law⟩⟩
  obtain ⟨C,cf,pass⟩ := cc w Choice (fun _ => id) tot
  obtainₛ F,ff,edge := ⟪i ∈ w ↦ f ∈ Y | f ∈ Y ∧ ∃ c ∈ R,
    rd_entry0_sat_l(i,c,C) ∧ GhDelayedGraphCode(v,R,T,U,V,E,d,c,f) ∧ GhSignedEdge(w,R,P,Q,tag,i,f)⟫ using I
  case total =>
    intro i iw
    obtain ⟨c,cR,ic⟩ := cf.2.2 i iw
    obtain ⟨_,_,f,fy,code,law⟩ := (read i c).mp (pass i c ic)
    exact ⟨f,fy,c,cR,ic,code,law⟩
  case unique =>
    rintro i _ f g ⟨fy,c,_,ic,r,_⟩ ⟨gy,c',_,ic',s,_⟩
    obtain rfl := cf.1.2 _ _ _ ic ic'
    have ff := (space f).mp fy
    have gg := (space g).mp gy
    apply ff.1.1.eq_of_pairMember_iff Z.1 gg.1.1
    intro x y
    exact ⟨fun xy =>
      have xr := ff.input_mem_of_pairMember xy
      have yr := ff.output_mem_of_pairMember xy
      (s x xr y yr).mp ((r x xr y yr).mpr xy),
      fun xy =>
      have xr := gg.input_mem_of_pairMember xy
      have yr := gg.output_mem_of_pairMember xy
      (r x xr y yr).mp ((s x xr y yr).mpr xy)⟩
  refine ⟨Y,F,space,ff,fun i f p => ?_⟩
  obtain ⟨_,_,_,_,_,_,law⟩ := (edge i f).mp p
  exact law

#print axioms gh_select_delayed_maps
end UltimateL.Intro.WeakCollapse
