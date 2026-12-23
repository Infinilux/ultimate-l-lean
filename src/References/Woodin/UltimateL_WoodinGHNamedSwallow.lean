import UltimateL_WoodinGHNamedPinnedBad

/-! In the unmatched branch the whole preceding rival target, hence its
actual successful witness and updated row, can be used as the next
challenge. The next x-copy contains both in its own cut. Either the
parents align and a literal old bad child reappears across the two
successive carriers, or there is an explicit old coordinate whose two
coherent x-images differ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F k g s a U D A Ab X : M.Domain}
local_alias "Sq" => GhNamedSquare Z H w B C T Y q x y α e V E m F
local_alias "Yes" => GhNamedYes Z H w B C T Y q x y α e V E m F
local_alias "Bi" => GhBiImage Z H w B C T Y q x y α e V E m F A

def GhShiftedInput (w V a f f' a₁ a₂ : M.Domain) : Prop :=
  ∃ n z z₁ z₂, M.mem n w ∧ M.mem z V ∧ Rd_entry_d n z a ∧ Rd_entry_d z z₁ f ∧ Rd_entry_d z z₂ f' ∧
    Rd_entry_d n z₁ a₁ ∧ Rd_entry_d n z₂ a₂ ∧ z₁ ≠ z₂

theorem gh_named_slot_shift {N N' f f' a₁ a₂ W₁ W₂ : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (wb : M.mem w B) (vc : M.mem V C)
    (old : M.IsSetFunctionFromTo J a w V) (fun1 : M.IsSetFunctionFromTo J a₁ w W₁)
    (fun2 : M.IsSetFunctionFromTo J a₂ w W₂)
    (one : GhHullMap Z w N B C f) (two : GhHullMap Z w N' B C f')
    (tn : M.TransitiveSet N) (tn' : M.TransitiveSet N') (aa : Rd_entry_d a a₁ f)
    (ab : Rd_entry_d a a₂ f') (ne : a₁ ≠ a₂) : GhShiftedInput (M:=M) w V a f f' a₁ a₂ := by
  classical
  apply Classical.byContradiction
  intro none
  apply ne
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fun1) (fn0_of_function_l K fun2)
  intro n nw
  obtain ⟨z,zv,nz⟩ := old.2.2 n nw
  obtain ⟨_,_,_,_,mc,mn,E₁⟩ := one.2.2.2.2
  obtain ⟨_,_,_,_,mc',mn',E₂⟩ := two.2.2.2.2
  obtain ⟨z₁,_,im⟩ := E₁.1.1.2.2 z (one.1 V vc z zv)
  obtain ⟨z₂,_,im'⟩ := E₂.1.1.2.2 z (two.1 V vc z zv)
  have x₁ := (E₁.entry_l Z hw one.1 tn mc mn (one.2.2.2.1 n (tb w wb n nw)) im aa).mp nz
  have x₂ := (E₂.entry_l Z hw two.1 tn' mc' mn' (two.2.2.2.1 n (tb w wb n nw)) im' ab).mp nz
  obtain rfl := Classical.byContradiction (p:=z₁ = z₂) fun dif => none ⟨n,z,z₁,z₂,nw,zv,nz,im,im',x₁,x₂,dif⟩
  exact ⟨z₁,x₁,x₂⟩

set_option maxHeartbeats 7600000 in
theorem gh_named_swallow_next {inst i j cx G stop goal : M.Domain}
    (hw : M.IsOmega w) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X Ab) (src : GhHoldTable Z C w V E m F cx R G)
    (tape : GhExitTape Z w q x α V m F k g) (sm : M.mem s m) (ae : M.mem a E)
    (rd : Rd_entry_d s inst F) (op : Sop_d J 3 inst i j) (js : M.mem j s)
    (no : ¬Ssat_d J V R E F m s a) (again : Yes s a) (ah : M.mem A H) (sh : M.mem stop H)
    (block : ∀ b, M.mem b D → ¬Bi stop s a b) (small : Kh_counted_d w goal) :
    ∃ N K₁ f back L W P U' D' YK a₁ t h N₂ K₂ f' back' L' W₂ P₂ U₂ D₂ Y₂ a₂ SX,
      M.mem goal N ∧ Sq N K₁ f back L W P U' D' YK ∧ Rd_entry_d a a₁ f ∧
      M.mem t U' ∧ Senv_update_d J a₁ i t h ∧ Ssat_d J U' YK D' F m j h ∧
      M.mem K₁ N₂ ∧ Sq N₂ K₂ f' back' L' W₂ P₂ U₂ D₂ Y₂ ∧ Rd_entry_d a a₂ f' ∧
      M.mem t W₂ ∧ M.mem h P₂ ∧ Ssat_d J U₂ Y₂ D₂ F m s a₂ ∧
      (∀ b, M.mem b D → ¬Rd_entry_d b a₂ L') ∧ (∃ c G, GhHoldTable Z N₂ w W₂ P₂ m F c SX G) ∧
      ((a₁ = a₂ ∧ GhRowSplit Z U' YK D' W₂ SX P₂ F m j h) ∨
        GhShiftedInput (M:=M) w V a f f' a₁ a₂) := by
  classical
  obtain ⟨N,K₁,f,back,L,W,P,U',D',YK,a₁,gn,_,_,sq,fa,yes,_⟩ :=
    gh_named_unmatched_replies Z hw hc ah again sh block small
  obtain ⟨N₂,K₂,f',back',L',W₂,P₂,U₂,D₂,Y₂,a₂,kin,_,_,sq₂,fa',yes',miss⟩ :=
    gh_named_unmatched_replies Z hw hc ah again sh block ((hc K₁).mp sq.2.1)
  have keep := sq
  have keep₂ := sq₂
  obtain ⟨_,_,_,fmap,top,_,arr,rn,rk,frame,frameK,_,typed,_,pd,_,_,_,evK⟩ := sq
  obtain ⟨_,_,_,fmap',top',_,_,rn',_,frame₂,_,img,typed',_⟩ := sq₂
  have nf := (gh_hold_frame Z hw rn top.1).mp frame
  have kf := (gh_hold_frame Z hw rk arr.1).mp frameK
  have nf₂ := (gh_hold_frame Z hw rn' top'.1).mp frame₂
  obtain ⟨wu,dp,_,_⟩ := gh_hold_nested Z arr.1 rk top'.1 (top'.1 K₁ kin) kf nf₂
  obtain ⟨wc,vc,es,pr,_,_⟩ := gh_hold_contents Z src
  have bp := typed a ae a₁ fa
  have bd := pd a₁ bp
  obtain ⟨t,h,tu,put,accept⟩ := (ssat_exists_l J Z pr evK rd op bd).mp yes
  have hd := gh_hold_sat_mem Z pr evK (pr.2.1.1.transitive s sm j js) accept
  obtain ⟨cx₂,SX,G₂,xTab⟩ := gh_hold_table Z hw top'.1 rn' nf₂ tape
  refine ⟨N,K₁,f,back,L,W,P,U',D',YK,a₁,t,h,N₂,K₂,f',back',L',W₂,P₂,U₂,D₂,Y₂,a₂,SX,
    gn,keep,fa,tu,put,accept,kin,keep₂,fa',wu t tu,dp h hd,yes',miss,⟨cx₂,G₂,xTab⟩,?_⟩
  have wb := (gh_hold_domain Z base).1
  obtain ⟨wt,wc₂,ps₂,_,_,ev₂⟩ := gh_hold_contents Z xTab
  have bp₂ := typed' a ae a₂ fa'
  by_cases eq : a₁ = a₂
  · have rows := gh_hold_transfer Z hw fmap' rc top'.1 rn' tb rb wb src xTab img
    have old := (rows s sm a ae a₂ fa').2
    exact .inl ⟨eq,accept,fun pos => no (old.mpr ((ssat_exists_l J Z pr ev₂ rd op bp₂).mpr
      ⟨t,h,wu t tu,eq ▸ put,pos⟩))⟩
  obtain ⟨wn,_,vN,_,ps⟩ := gh_hold_domain Z nf
  exact .inr (gh_named_slot_shift Z hw tb wb vc ((gh_move_stable Z fmap.1 rc wc vc es a ae).1)
    ((gh_move_stable Z top.1 rn wn vN ps a₁ bp).1) ((gh_move_stable Z top'.1 rn' wt wc₂ ps₂ a₂ bp₂).1)
    fmap fmap' top.1 top'.1 fa fa' eq)

#print axioms gh_named_slot_shift
#print axioms gh_named_swallow_next
end UltimateL.Intro.RankMarker
