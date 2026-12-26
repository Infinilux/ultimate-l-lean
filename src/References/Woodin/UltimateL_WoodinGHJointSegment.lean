import UltimateL_WoodinGHWitnessVoteExit

/-! Joint reflection need not use the seed of the cut. Combine
transitive segments by tagging their real enumerations as in
Remark44JensenCover. The additional set of reals can be arbitrary. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {θ γ δ H L G : M.Domain} (th : Theta J R θ)
    (br : M.MemberSubset B R) (st : Seed (M:=M) B R T) (all : ∀ y, La_d T y)

def GhRealSegment (R X : M.Domain) : Prop :=
  M.TransitiveSet X ∧ ∃ F, M.IsSetFunctionFromTo J F R X ∧ M.IsSetSurjectiveOnto J F R X

include real in
set_option maxHeartbeats 1600000 in
theorem gh_joint_segment (hs : GhRealSegment Z R S) (hh : GhRealSegment Z R H) :
    ∃ U, GhRealSegment Z R U ∧ M.MemberSubset S U ∧ M.MemberSubset H U := by
  obtain ⟨ts,f,fF,fO⟩ := hs
  obtain ⟨th',g,gF,gO⟩ := hh
  obtainₛ U,un := ⟪S ∪ H⟫
  have su : M.MemberSubset S U := fun v vs => (un v).mpr (.inl vs)
  have hu : M.MemberSubset H U := fun v vh => (un v).mpr (.inr vh)
  refine ⟨U,⟨?_,?_⟩,su,hu⟩
  · intro x xu y yx
    exact ((un x).mp xu).elim (fun xs => su y (ts x xs y yx)) (fun xh => hu y (th' x xh y yx))
  obtain ⟨N,j⟩ := npair_exists_l J Z real.1
  obtain ⟨b,bR,c,cR,neq⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtainₛ (point) F,hF,read := ⟪x ∈ R ↦ v ∈ U | ∃ p ∈ R, ∃ q ∈ R,
    Rp_d(N,p,q,x) ∧ ((p = b ∧ rd_entry0_sat_l(q,v,f)) ∨
      (p ≠ b ∧ rd_entry0_sat_l(q,v,g)))⟫ using J
  case value =>
    intro x hx
    obtain ⟨p,q,fp,fq,pq⟩ := rp_decode_l J Z j ((real.2 x).mp hx)
    have pr := (real.2 p).mpr fp
    have qr := (real.2 q).mpr fq
    have unique {p' q'} (pR : M.mem p' R) (qR : M.mem q' R) (pq' : Rp_d J N p' q' x) :=
      rp_injective_l J Z.1 j fp fq ((real.2 p').mp pR) ((real.2 q').mp qR) pq pq'
    by_cases h : p = b
    · obtain ⟨v,vs,qv⟩ := fF.2.2 q qr
      refine ⟨v,(un v).mpr (.inl vs),⟨p,pr,q,qr,pq,.inl ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => fF.1.2 _ _ _ qv hy.2) (fun hy => (hy.1 h).elim)
    · obtain ⟨v,vh,qv⟩ := gF.2.2 q qr
      refine ⟨v,(un v).mpr (.inr vh),⟨p,pr,q,qr,pq,.inr ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => (h hy.1).elim) (fun hy => gF.1.2 _ _ _ qv hy.2)
  refine ⟨F,hF,?_⟩
  intro v hv
  rcases (un v).mp hv with vs | vh
  · obtain ⟨q,qr,qv⟩ := fO v vs
    obtain ⟨x,fx,bq⟩ := rp_exists_l J Z j ((real.2 b).mp bR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,b,bR,q,qr,bq,.inl ⟨rfl,qv⟩⟩⟩
  · obtain ⟨q,qr,qv⟩ := gO v vh
    obtain ⟨x,fx,cq⟩ := rp_exists_l J Z j ((real.2 c).mp cR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,c,cR,q,qr,cq,.inr ⟨neq.symm,qv⟩⟩⟩

include real th ar seed ju in
theorem gh_segment_over_level (kt : M.mem κ θ) :
    ∃ L, GhRealSegment Z R L ∧ M.mem U L ∧ M.mem S L := by
  obtain ⟨γ,gt,kg⟩ := (gh_theta_limit Z real th).2.2 κ kt
  obtain ⟨L,jl⟩ := ja_value_exists_l S P₀ γ
  have lev : Ja_d (M:=M) S γ L := ⟨th.1.mem gt,jl⟩
  obtain ⟨i,ig,min⟩ := KP.mem_minimal_exists_d K ⟨κ,kg⟩
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ i
  have eq := Relative.ja_zero_l S P₀ (fun v vi => min v (lev.1.transitive i ig v vi) vi) jc
  exact ⟨L,⟨ja_transitive_l S P₀ seed.transitive jl,
    ja_below_theta_surjected_by_reals Z real th gt ar seed lev⟩,
    ja_mem_l S P₀ kg ju.2 jl,eq ▸ ja_mem_l S P₀ ig jc jl⟩

include real th ar seed ju br st in
theorem gh_joint_seed_segment (kt : M.mem κ θ) (hr : M.MemberSubset H R) :
    ∃ L, GhRealSegment Z R L ∧ M.mem U L ∧ M.mem T L ∧ M.mem H L ∧ M.mem R L := by
  obtain ⟨L,l,ul,_⟩ := gh_segment_over_level Z real ar seed ju th kt
  obtain ⟨W,jw⟩ := ja_value_exists_l T P₀ κ
  obtain ⟨C,c,_,tc⟩ := gh_segment_over_level Z real br st (U:=W) ⟨ju.1,jw⟩ th kt
  obtain ⟨V,v,lv,cv⟩ := gh_joint_segment Z real l c
  obtain ⟨D,d⟩ := seed_exists Z H R
  obtain ⟨Q,b,vb,db⟩ := gh_joint_segment Z real v
    (H:=D) ⟨d.transitive,seed_surjected_by_reals Z real hr d⟩
  obtain ⟨p,pair,tc'⟩ := d
  exact ⟨Q,b,vb U (lv U ul),vb T (cv T tc),
    db H (tc'.1 p tc'.2.1 H ((pair H).mpr (.inl rfl))),
    db R (tc'.1 p tc'.2.1 R ((pair R).mpr (.inr rfl)))⟩

#print axioms gh_joint_segment
#print axioms gh_segment_over_level
#print axioms gh_joint_seed_segment
end UltimateL.Intro.RankMarker
