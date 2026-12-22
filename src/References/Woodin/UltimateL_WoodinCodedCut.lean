import UltimateL_WoodinBaireCut
import YesMetaZFC.SetTheory.RankImage

/-! Descent of actual set codes through a rank cut. All surjections
are sets of the ambient first-order model. Neither countability of
that model nor an external enumeration can replace them. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Trim a surjection to any nonempty initial segment using a fixed
default output. The range may originally be any superset of Θ. -/
theorem surjection_excludes_theta {r X f θ : M.Domain} (ht : Theta I r θ)
    (fn : M.IsSetFunctionFromTo I f r X) (onto : M.IsSetSurjectiveOnto I f r X) :
    ¬ M.MemberSubset θ X := by
  intro sub
  obtain ⟨e,he⟩ := ht.2.1.1
  obtainₛ (point) g,fg,law := ⟪x ∈ r ↦ a ∈ θ |
    (a ∈ θ ∧ rd_entry0_sat_l(x,a,f)) ∨
    (a = e ∧ ¬(∃ b ∈ θ, rd_entry0_sat_l(x,b,f)))⟫ using I
  case value =>
    intro x _
    by_cases h : ∃ b, M.mem b θ ∧ Rd_entry_d x b f
    · obtain ⟨b,hb,xb⟩ := h
      exact ⟨b,hb,.inl ⟨hb,xb⟩,fun a t =>
        t.elim (fun ha => fn.1.2 x b a xb ha.2) (fun bad => (bad.2 ⟨b,hb,xb⟩).elim)⟩
    · exact ⟨e,he,.inr ⟨rfl,h⟩,fun a t =>
        t.elim (fun ha => (h ⟨a,ha⟩).elim) (fun h' => h'.1.symm)⟩
  apply ht.2.1.2
  refine ⟨g,fg,?_⟩
  intro a ha
  obtain ⟨x,hx,xa⟩ := onto a (sub a ha)
  exact ⟨x,hx,(law x a).mpr ⟨hx,.inl ⟨ha,xa⟩⟩⟩

theorem surjection_below_theta {r β f θ : M.Domain} (ht : Theta I r θ)
    (o : M.IsOrdinal β) (fn : M.IsSetFunctionFromTo I f r β)
    (onto : M.IsSetSurjectiveOnto I f r β) : M.mem β θ := by
  have no := surjection_excludes_theta Z ht fn onto
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o ht.1 with e | lt | gt
  · subst β
    exact (no (fun _ => id)).elim
  · exact lt
  · exact (no (o.transitive.memberSubset gt)).elim

/-- The entire transitive set, even when it is not an ordinal, belongs
to VΘ. Compose the given code with the gap-free rank image in ZF. -/
theorem coded_transitive_mem {r X f θ V : M.Domain} (ht : Theta I r θ)
    (rank : V_d I θ V) (tx : M.TransitiveSet X)
    (fn : M.IsSetFunctionFromTo I f r X) (onto : M.IsSetSurjectiveOnto I f r X) :
    M.mem X V := by
  obtain ⟨α,F,oa,hF,sF,ev⟩ := ZF.rk_image_l I Z tx
  obtainₛ (point) g,fg,law := ⟪x ∈ r ↦ a ∈ α |
    ∃ y ∈ X, rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,a,F)⟫ using I
  case value =>
    intro x hx
    obtain ⟨y,hy,xy⟩ := fn.2.2 x hx
    obtain ⟨a,ha,ya⟩ := hF.2.2 y hy
    refine ⟨a,ha,⟨y,hy,xy,ya⟩,?_⟩
    rintro b ⟨z,_,xz,zb⟩
    obtain rfl := fn.1.2 x y z xy xz
    exact hF.1.2 y a b ya zb
  have lt : M.mem α θ := by
    apply surjection_below_theta Z ht oa fg
    intro a ha
    obtain ⟨y,hy,ya⟩ := sF a ha
    obtain ⟨x,hx,xy⟩ := onto y hy
    exact ⟨x,hx,(law x a).mpr ⟨hx,y,hy,xy,ya⟩⟩
  obtain ⟨U,hU⟩ := ZF.v_exists_l I Z oa
  refine (ZF.v_unfold_l I Z rank X).mpr ⟨α,U,lt,hU,?_⟩
  intro y hy
  obtain ⟨a,ha,ya⟩ := hF.2.2 y hy
  exact (ZF.rk_mem_l I Z ((ev y a).mp ya).2 hU).mpr ha

variable (d : RankCut Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)
local_alias "tr" => v_transitive_l I d.rank

include k in
theorem coded_set_low {r : K.Domain} {X f : M.Domain} (tx : M.TransitiveSet X)
    (fn : M.IsSetFunctionFromTo I f r.val X) (onto : M.IsSetSurjectiveOnto I f r.val X) :
    M.mem X d.X := by
  obtain ⟨θ,ht⟩ := theta_exists Z r.val
  obtain ⟨V,hV⟩ := ZF.v_exists_l I Z ht.1
  exact tr V (ZF.v_mem_l I Z hV d.rank (theta_below_cut Z d k ht)) X
    (coded_transitive_mem Z ht hV tx fn onto)

/-- Recover the structure and the original code graph, with its
surjectivity, in the cut. No new choice of codes is required. -/
theorem coded_set_down {r : K.Domain} {X f : M.Domain} (tx : M.TransitiveSet X)
    (fn : M.IsSetFunctionFromTo I f r.val X) (onto : M.IsSetSurjectiveOnto I f r.val X) :
    ∃ a g : K.Domain, a.val = X ∧ g.val = f ∧ K.TransitiveSet a ∧
      K.IsSetFunctionFromTo J g r a ∧ K.IsSetSurjectiveOnto J g r a := by
  let a : K.Domain := ⟨X,coded_set_low Z d k tx fn onto⟩
  let g : K.Domain := ⟨f,graph_low Z d k (a := a) fn⟩
  refine ⟨a,g,rfl,rfl,fun y hy z hz => tx y.val hy z.val hz,
    fn0_function_l (ZF.modelsKP k) ((rt_fn_l tr d.ne Z.1 r a g).mpr
      (fn0_of_function_l (ZF.modelsKP Z) fn)),?_⟩
  intro y hy
  obtain ⟨x,hx,xy⟩ := onto y.val hy
  let t : K.Domain := ⟨x,tr _ r.property _ hx⟩
  exact ⟨t,hx,(rt_entry_l tr d.ne Z.1 t y g).mpr xy⟩

#print axioms coded_set_down
end UltimateL.Intro.RankMarker
