import UltimateL_WoodinGHCorrectType

/-! # Ordinal quotient coordinates of the club measure

For any small nonempty support with a countably complete measure, the
ordinal class of the assigned ranks is a diffuse coordinate. Representatives
of individual quotient points are bounded. Moving into a tail club rules
out the entire corresponding fiber, even for principal input measures. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ A X D U G δ q t θ e : M.Domain}
    (reg : M.IsRegularCardinal J κ) (small : M.mem θ κ)
    (enumerate : M.IsSetFunctionFromTo J e θ D) (onto : M.IsSetSurjectiveOnto J e θ D)
    (ultra : Maximal_d (ℳ := M) D U) (quot : Rq_ordinal_quotient_d Z D κ U G δ q)
    (idx : Fn0_d D A t)

include reg small enumerate onto ultra quot idx in
theorem gh_quotient_escape {y : M.Domain} (yd : M.mem y δ) :
    ∃ C, Oc_club_d κ C ∧ ∀ a, Fn0_d A κ a → GhInside a C →
      ∀ g z, Cp0_d D A κ t a g → Rd_entry_d g z q → M.mem y z := by
  obtain ⟨f,fg,fy⟩ := quot.onto y yd
  have ff := (quot.space f).mp fg
  obtainₛ h,hf,read := ⟪f ∘ e⟫ via enumerate, ff
  obtainₛ R,ran := ⟪ranₛ(h)⟫ via hf
  obtain ⟨β,bk,bound⟩ := (reg.range_bounded_of_domain_mem Z J small hf ran).exists_bound
  obtain ⟨C,hc,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal bk
  refine ⟨C,hc,?_⟩
  intro a af ac g z tg gz
  refine ((quot.read f g y z fy gz).2).mpr ⟨D,ultra.1.2.1,?_⟩
  intro i hi
  obtain ⟨u,uk,iu⟩ := ff.2.2 i hi
  obtain ⟨j,hj,ji⟩ := onto i hi
  have ur : M.mem u R := (ran u).mpr ⟨j,(read j u).mpr ⟨hj,i,ji,iu⟩⟩
  obtain ⟨l,_,il⟩ := idx.2.1 i hi
  obtain ⟨v,vk,lv⟩ := af.2.1 l (idx.bound_l il).2
  have bv := ((tail v).mp (ac l v lv)).2
  exact ⟨u,uk,v,vk,iu,(tg.value_l idx af il).mpr lv,(bound u ur).elim
    (fun eq => eq.symm ▸ bv) (fun lt => (reg.isCardinal.1.mem vk).transitive β bv u lt)⟩

include quot idx in
theorem gh_quotient_map (assign : ∀ a, M.mem a X → Fn0_d A κ a) :
    ∃ F, Fn0_d X δ F ∧ ∀ a y, Rd_entry_d a y F ↔
      M.mem a X ∧ ∃ g, Cp0_d D A κ t a g ∧ Rd_entry_d g y q := by
  obtain ⟨B,space⟩ := ZF.exists_functionSpace Z J A κ
  obtain ⟨r,rf,law⟩ := cp0_projection_l K idx ((rq_words_l Z).mpr space)
    ((rq_words_l Z).mpr quot.space)
  obtain ⟨s,cut⟩ := ZF.exists_restriction Z J r X
  have sf := cut.isSetFunctionFromTo (fn0_function_l K rf)
    (fun a h => (space a).mpr (fn0_function_l K (assign a h)))
  obtainₛ F,ff,read := ⟪q ∘ s⟫ via sf, quot.function
  refine ⟨F,fn0_of_function_l K ff,fun a y => ⟨?_,?_⟩⟩
  · intro ay
    obtain ⟨ax,g,ag,gy⟩ := (read a y).mp ay
    exact ⟨ax,g,((law a g).mp (((cut.2 a g).mp ag).2)).2,gy⟩
  · rintro ⟨ax,g,comp,gy⟩
    exact (read a y).mpr ⟨ax,g,(cut.2 a g).mpr ⟨ax,(law a g).mpr
      ⟨(space a).mpr (fn0_function_l K (assign a ax)),comp⟩⟩,gy⟩

include reg small enumerate onto ultra quot idx in
theorem gh_quotient_measure (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (assign : ∀ a, M.mem a X → Fn0_d A κ a)
    (rich : ∀ C, Oc_club_d κ C → ∃ a, M.mem a X ∧ GhInside a C)
    (part : GhPartition (M := M) κ X) :
    ∃ F V, Fn0_d X δ F ∧ (∀ a y, Rd_entry_d a y F ↔
      M.mem a X ∧ ∃ g, Cp0_d D A κ t a g ∧ Rd_entry_d g y q) ∧
      GhClubImage (M := M) κ X δ F V ∧ Maximal_d (ℳ := M) δ V ∧
      Ed_complete_d κ δ V ∧ Ed_nonprincipal_d V := by
  obtain ⟨F,fn,read⟩ := gh_quotient_map Z quot idx assign
  obtain ⟨V,im,u,c⟩ := gh_image_measure Z hw wk reg rich part fn
  refine ⟨F,V,fn,read,im,u,c,gh_image_nonprincipal Z hw wk reg rich fn im ?_⟩
  intro y yd
  obtain ⟨C,hc,gt⟩ := gh_quotient_escape Z reg small enumerate onto ultra quot idx yd
  refine ⟨C,hc,?_⟩
  intro a ax ac ay
  obtain ⟨_,g,tg,gy⟩ := (read a y).mp ay
  exact KP.mem_irrefl_d K y (gt a (assign a ax) ac g y tg gy)

#print axioms gh_quotient_escape
#print axioms gh_quotient_map
#print axioms gh_quotient_measure
end UltimateL.Intro.RankMarker
