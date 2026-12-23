import UltimateL_WoodinGHPathPrefix

/-! Any live finite path can be lengthened as far as desired and
refined to exclude a prescribed output. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

variable (type : ∀ f x, Rd_entry_d (M:=M) f x F → Fn0_d w A f)
    (pool : ∀ p, M.mem p T ↔ (∃ n, M.mem n w ∧ Fn0_d n A p) ∧ GhLivePath (M:=M) F p)
variable (ha : Hod_d A) (od : Od_d F) (sep : GhPathSeparates (M:=M) w F)

theorem gh_path_through_down (pt : M.MemberSubset p t)
    (h : GhPathThrough (M:=M) F t x) : GhPathThrough (M:=M) F p x := by
  obtain ⟨a,s,e⟩ := h
  exact ⟨a,fun z hz => s z (pt z hz),e⟩

include Z hw type pool in
theorem gh_path_lengthen (pt : M.mem p T) (mw : M.mem m w) :
    ∃ t, M.mem t T ∧ M.MemberSubset p t ∧ ∃ v, Rd_entry_d m v t := by
  obtain ⟨⟨n,nw,pf⟩,x,non,f,sub,fx⟩ := (pool p).mp pt
  obtain ⟨j,sj,jw⟩ := hw.1.2 _ mw
  obtain ⟨l,lw,nl,jl⟩ := gh_path_bound Z hw nw jw
  obtain ⟨t,tf,ts⟩ := gh_path_restrict Z hw lw (type f x fx)
  obtain ⟨v,_,mv⟩ := tf.2.1 _ (jl _ sj.predecessor_mem)
  exact ⟨t,(pool t).mpr ⟨⟨l,lw,tf⟩,x,non,f,ts,fx⟩,
    gh_path_below Z pf tf (type f x fx) sub ts nl,v,mv⟩

include Z hw type pool ha od sep in
theorem gh_path_escape (pt : M.mem p T) (y : M.Domain) :
    ∃ t, M.mem t T ∧ M.MemberSubset p t ∧ ¬ GhPathThrough (M:=M) F t y := by
  obtain ⟨⟨n,nw,pf⟩,live⟩ := (pool p).mp pt
  have op := hod_od_l (gh_path_word Z hw ha nw pf)
  obtain ⟨x,⟨non,f,sub,fx⟩,ne⟩ := gh_path_split Z hw od op live y
  obtain ⟨m,mw,avoid⟩ := sep f x y fx ne
  obtain ⟨l,lw,nl,ml⟩ := gh_path_bound Z hw nw mw
  obtain ⟨t,tf,ts⟩ := gh_path_restrict Z hw lw (type f x fx)
  refine ⟨t,(pool t).mpr ⟨⟨l,lw,tf⟩,x,non,f,ts,fx⟩,
    gh_path_below Z pf tf (type f x fx) sub ts nl,?_⟩
  rintro ⟨g,tg,gy⟩
  exact avoid g gy (gh_near_down ml (gh_path_near Z tf (type f x fx) (type g y gy) ts tg))

#print axioms gh_path_through_down
#print axioms gh_path_lengthen
#print axioms gh_path_escape
end UltimateL.Intro.RankMarker
