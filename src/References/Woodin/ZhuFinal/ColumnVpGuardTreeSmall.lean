import ColumnVpGuardTree
import UltimateL_SteelForcingLift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro UltimateL.Sealing.Reduction UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpLetterCode / vpLetterCode_m (w Q X v d) in M using J,Z :=
  ⟪∃ p ∈ Q,∃ x ∈ X,kpair0_sat_l(v,p,x) ∧
    ∃ i ∈ w,∃ j ∈ w,kpair0_sat_l(x,i,j) ∧ ∃ k ∈ w,Oc_pair_d(i,j,k) ∧ kpair0_sat_l(d,k,p)⟫

include Z in
theorem vp_letter_injection {w Q X V D : M.Domain}
    (hw : M.IsOmega w) (xp : M.IsCartesianProduct J X w w)
    (vp : M.IsCartesianProduct J V Q X) (dp : M.IsCartesianProduct J D w Q) :
    ∃ f,M.IsSetInjectionFromTo J f V D := by
  obtainₛ (point) f,ff,fr := ⟪v ∈ V ↦ d ∈ D | d ∈ D ∧ VpLetterCode(w,Q,X,v,d)⟫ using J
  case total =>
    intro v vv
    obtain ⟨p,pQ,x,xX,vpx⟩ := (vp v).mp vv
    obtain ⟨i,iw,j,jw,xij⟩ := (xp x).mp xX
    have o := hw.isOrdinal K
    obtain ⟨k,ijk⟩ := oc_pair_exists_l J Z (o.mem iw) (o.mem jw)
    have kw := oc_pair_natural_l J Z hw iw jw ijk
    obtain ⟨d,dkp⟩ := J.total k p
    exact ⟨d,(dp d).mpr ⟨k,kw,p,pQ,dkp⟩,p,pQ,x,xX,vpx,i,iw,j,jw,xij,k,kw,ijk,dkp⟩
  case unique =>
    intro v vv d e ⟨_,p,pQ,x,xX,vpx,i,iw,j,jw,xij,k,kw,ijk,dkp⟩
      ⟨_,p',p'Q,x',x'X,vp'x',i',i'w,j',j'w,x'i'j',k',k'w,i'j'k',ek'p'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vpx vp'x'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xij x'i'j'
    have eq := oc_pair_unique_l J Z ijk i'j'k'
    exact kpair_unique_l M Z.1 dkp (eq.symm ▸ ek'p')
  refine ⟨f,ff,?_⟩
  intro v e d vd ed
  obtain ⟨_,_,p,pQ,x,xX,vpx,i,iw,j,jw,xij,k,kw,ijk,dkp⟩ := (fr v d).mp vd
  obtain ⟨_,_,p',p'Q,x',x'X,ep'x',i',i'w,j',j'w,x'i'j',k',k'w,i'j'k',dk'p'⟩ := (fr e d).mp ed
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M dkp dk'p'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z ijk i'j'k'
  have eq := kpair_unique_l M Z.1 xij x'i'j'
  exact kpair_unique_l M Z.1 vpx (eq.symm ▸ ep'x')

include Z in
theorem vp_guard_tree_small {w R θ Q F C B L z E T σ Y : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (qθ : M.mem Q θ)
    (fs : Fseq_space_d J w Q F)
    (digits : ∀ p a,Rd_entry_d p a T → ∃ i,M.mem i w ∧ ∃ n,M.mem n w ∧ KPair_d M a i n)
    (win : OrdWinner Z true w Q F σ (VpPlayGood (M:=M) w R Y C B L z E T))
    (coverage : ∀ y,M.mem y Y → ∃ play P,Fn0_d w Q play ∧ Gm_follows_d J true w σ play ∧
      VpPlayRange (M:=M) w play P ∧ VpGameOutput (M:=M) C B L z E T P y) :
    ∃ ρ,M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ Y := by
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct Z J w w
  obtain ⟨V,vp⟩ := ZF.exists_cartesianProduct Z J Q X
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct Z J w Q
  obtain ⟨f,fi⟩ := vp_letter_injection Z real.1 xp vp dp
  obtain ⟨ρ,j,ρθ,_,ji⟩ := gh_packed_letters Z dp real th qθ
  obtain ⟨e,ei⟩ := ZF.exists_compositionInjection Z J fi ji
  obtain ⟨A,G,S,ap,gs,tree,read⟩ := vp_guard_tree_projection Z real fs xp vp digits win coverage
  obtain ⟨D',dp'⟩ := ZF.exists_cartesianProduct Z J w ρ
  obtain ⟨G',gs'⟩ := ZF.fseq_space_exists_l J Z real.1 D'
  obtain ⟨g,gi⟩ := exists_coord_inj Z ap dp' ei
  obtain ⟨U,ut,_,same⟩ := recode_tree_of_inj Z real.1 gi gs gs' tree
  exact ⟨ρ,ρθ,D',G',U,dp',gs',ut,fun x xf=>(same x).trans (read x xf)⟩

#print axioms vp_guard_tree_small
end UltimateL.RouteCol
