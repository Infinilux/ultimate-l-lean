import UltimateL_WoodinGHMartinBallotRuns

/-! The actual leftmost bad witnesses determine unique first cuts.
Their weak lexicographic comparison is transitive even for unequal
cut lengths and nonstandard finite histories. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

def GhMSBadLE (w δ Q H T G n x y : M.Domain) : Prop :=
  ∃ a b u v, GhMSLeftWitness Z w δ Q H T x a ∧ GhMSLeftWitness Z w δ Q H T y b ∧
    GhMSCut (M:=M) w δ G n a u ∧ GhMSCut (M:=M) w δ G n b v ∧ GhMSCutLex (M:=M) w u v

theorem gh_martin_cut_unique (hw : M.IsOmega w)
    (af : M.IsSetFunction J a) (left : GhMSCut (M:=M) w δ G n a u)
    (right : GhMSCut (M:=M) w δ G n a v) : u = v := by
  obtain ⟨i,iw,uf,ua,out,early⟩ := left
  obtain ⟨j,jw,vf,va,out',early'⟩ := right
  rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|lt|gt
  · subst j
    exact ((ds_restrict_iff_l J (fn0_function_l K uf) af).mpr ua).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K vf) af).mpr va)
  · exact (out (early' i lt u ⟨uf,ua⟩)).elim
  · exact (out' (early j gt v ⟨vf,va⟩)).elim

include Z in
theorem gh_martin_cut_trans (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    {l : M.Domain} (vf : Fn0_d m δ v) (tf : Fn0_d l δ t) (uv : GhMSCutLex (M:=M) w u v) (vt : GhMSCutLex (M:=M) w v t) :
    GhMSCutLex (M:=M) w u t := by
  rcases uv with eq|⟨i,iw,near,a,b,ia,ib,ab⟩
  · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ vt
  rcases vt with eq|⟨j,jw,close,c,d,jc,jd,cd⟩
  · exact (Z.1.eq_of_same_members _ _ eq) ▸
      (show GhMSCutLex (M:=M) w u v from .inr ⟨i,iw,near,a,b,ia,ib,ab⟩)
  right
  rcases (hw.isOrdinal K).compare_eq_l Z.1 iw jw with eq|lt|gt
  · subst j
    obtain rfl := (fn0_function_l K vf).1.2 i b c ib jc
    refine ⟨i,iw,fun k ki p => (near k ki p).trans (close k ki p),a,d,ia,jd,?_⟩
    exact (od.mem (tf.bound_l jd).2).transitive b cd a ab
  · exact ⟨i,iw,fun k ki p => (near k ki p).trans
      (close k (((hw.isOrdinal K).mem jw).transitive i lt k ki) p),a,b,ia,(close i lt b).mp ib,ab⟩
  · exact ⟨j,jw,fun k kj p => (near k (((hw.isOrdinal K).mem iw).transitive j gt k kj) p).trans
      (close k kj p),c,d,(near j gt c).mpr jc,jd,cd⟩

theorem gh_martin_bad_trans (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (pair : M.IsCartesianProduct J Q w δ)
    (xy : GhMSBadLE Z w δ Q H T G n x y) (yz : GhMSBadLE Z w δ Q H T G n y z) :
    GhMSBadLE Z w δ Q H T G n x z := by
  obtain ⟨a,b,u,v,left,mid,ac,bc,first⟩ := xy
  obtain ⟨b',d,v',s,mid',last,bc',dc,second⟩ := yz
  obtain ⟨p,bl,by'⟩ := mid
  obtain ⟨p',bl',by''⟩ := mid'
  obtain rfl := gh_chart_leftmost_unique Z hw od pair bl bl'
  obtain rfl : b = b' := by'.1.1.1.eq_of_pairMember_iff Z.1 by''.1.1.1 fun i d =>
    (by'.2 i d).trans (by''.2 i d).symm
  obtain rfl := gh_martin_cut_unique Z hw by'.1.1 bc bc'
  obtain ⟨_,_,vf,_⟩ := bc
  have copy := dc
  obtain ⟨_,_,tf,_⟩ := copy
  exact ⟨a,d,u,s,left,last,ac,dc,gh_martin_cut_trans Z hw od vf tf first second⟩

#print axioms gh_martin_cut_unique
#print axioms gh_martin_cut_trans
#print axioms gh_martin_bad_trans
end UltimateL.Intro.RankMarker
