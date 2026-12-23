import UltimateL_WoodinGHNamedSwallow

/-! After swallowing the whole previous rival square, compare both
updates with the literal previous successful value *in one actual new
x evaluator*. A genuine later atom reads the changed common source
coordinate if the literal cross-model split does not already persist. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {H w B C T Y q x y α e V R E m F k g s a U D A X Ab : M.Domain}
variable {N K₁ f back L W P U' D' YK a₁ t h N₂ K₂ f' back' L' W₂ P₂ U₂ D₂ Y₂ a₂ SX : M.Domain}
local_alias "Sq" => GhNamedSquare Z H w B C T Y q x y α e V E m F
local_alias "Yes" => GhNamedYes Z H w B C T Y q x y α e V E m F
local_alias "Bi" => GhBiImage Z H w B C T Y q x y α e V E m F A

def GhSwallowedRead (w V a f f' W SX P F m j h h₂ i : M.Domain) : Prop :=
  ∃ n z z₁ z₂, M.mem n w ∧ n ≠ i ∧ M.mem z V ∧ Rd_entry_d n z a ∧
    Rd_entry_d z z₁ f ∧ Rd_entry_d z z₂ f' ∧ z₁ ≠ z₂ ∧ GhLiveAtomicPlay Z w W SX P F m j h h₂ n z₁ z₂

set_option maxHeartbeats 6300000 in
theorem gh_swallow_read {inst i j cx G cx₂ G₂ : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X Ab) (src : GhHoldTable Z C w V E m F cx R G)
    (dst : GhHoldTable Z N₂ w W₂ P₂ m F cx₂ SX G₂)
    (sm : M.mem s m) (ae : M.mem a E) (rd : Rd_entry_d s inst F) (op : Sop_d J 3 inst i j)
    (iw : M.mem i w) (js : M.mem j s) (no : ¬Ssat_d J V R E F m s a)
    (one : Sq N K₁ f back L W P U' D' YK) (two : Sq N₂ K₂ f' back' L' W₂ P₂ U₂ D₂ Y₂)
    (kin : M.mem K₁ N₂) (aa : Rd_entry_d a a₁ f) (ab : Rd_entry_d a a₂ f')
    (tu : M.mem t U') (put : Senv_update_d J a₁ i t h) (oldYes : Ssat_d J U' YK D' F m j h) :
    GhRowSplit Z U' YK D' W₂ SX P₂ F m j h ∨
    ∃ h₂, Senv_update_d J a₂ i t h₂ ∧ Ssat_d J W₂ SX P₂ F m j h ∧ ¬Ssat_d J W₂ SX P₂ F m j h₂ ∧
      GhSwallowedRead Z w V a f f' W₂ SX P₂ F m j h h₂ i := by
  classical
  by_cases pos : Ssat_d J W₂ SX P₂ F m j h
  · right
    obtain ⟨_,_,_,map,up,_,arrow,_,rk,_,fr₁,_,_,_,_,_,_,_,evK⟩ := one
    obtain ⟨_,_,_,map',up',_,_,rn',_,fr₂,_,img,type,_,_,_⟩ := two
    have kf := (gh_hold_frame Z hw rk arrow.1).mp fr₁
    have nf₂ := (gh_hold_frame Z hw rn' up'.1).mp fr₂
    obtain ⟨wu,_,_,_⟩ := gh_hold_nested Z arrow.1 rk up'.1 (up'.1 K₁ kin) kf nf₂
    obtain ⟨wc,vc,es,pr,_,_⟩ := gh_hold_contents Z src
    obtain ⟨wt,wc₂,ps,_,_,ev⟩ := gh_hold_contents Z dst
    have stable := gh_move_stable Z up'.1 rn' wt wc₂ ps
    have ap := type a ae a₂ ab
    have wb := (gh_hold_domain Z base).1
    have rows := gh_hold_transfer Z hw map' rc up'.1 rn' tb rb wb src dst img
    have same := (rows s sm a ae a₂ ab).2
    have tw := wu t tu
    obtain ⟨h₂,upd,_⟩ := senv_update_exists_l J Z (stable a₂ ap).1 iw tw
    have hp₂ := (stable a₂ ap).2 i iw t tw h₂ upd
    have jm := pr.2.1.1.transitive s sm j js
    have hp := gh_hold_sat_mem Z pr ev jm pos
    have neg := fun hit => no (same.mpr ((ssat_exists_l J Z pr ev rd op ap).mpr ⟨t,h₂,tw,upd,hit⟩))
    obtain ⟨Q,G,r,b,b',n,z₁,z₂,diag,corr,play,atom,nw,nz,nt,ne,hn,h₂n⟩ :=
      gh_pivot_sync_atomic Z pr ev stable jm hp hp₂ (fun eq => neg (eq.mp pos))
    have ni : n ≠ i := by
      intro eq
      have eq₁ := ((put.2 n z₁).mp hn).resolve_right (fun h => h.1 eq)
      have eq₂ := ((upd.2 n z₂).mp h₂n).resolve_right (fun h => h.1 eq)
      exact ne (eq₁.2.trans eq₂.2.symm)
    have old₁ := (((put.2 n z₁).mp hn).resolve_left (fun h => ni h.1)).2
    have old₂ := (((upd.2 n z₂).mp h₂n).resolve_left (fun h => ni h.1)).2
    obtain ⟨z,zv,old⟩ := (gh_move_stable Z map.1 rc wc vc es a ae).1.2.2 n nw
    obtain ⟨_,_,_,_,mc,mn,emb⟩ := map.2.2.2.2
    obtain ⟨_,_,_,_,mc',mn',emb'⟩ := map'.2.2.2.2
    obtain ⟨v₁,_,im⟩ := emb.1.1.2.2 z (map.1 V vc z zv)
    obtain ⟨v₂,_,im'⟩ := emb'.1.1.2.2 z (map'.1 V vc z zv)
    have nfix := map.2.2.2.1 n (tb w wb n nw)
    have nfix' := map'.2.2.2.1 n (tb w wb n nw)
    have en := (emb.entry_l Z hw map.1 up.1 mc mn nfix im aa).mp old
    have en' := (emb'.entry_l Z hw map'.1 up'.1 mc' mn' nfix' im' ab).mp old
    have hv₁ := (put.2 n v₁).mpr (.inr ⟨ni,en⟩)
    have uniq₁ := (stable h hp).1.1.2 n v₁ z₁ hv₁ hn
    have uniq₂ := (stable a₂ ap).1.1.2 n v₂ z₂ en' old₂
    exact ⟨h₂,upd,pos,neg,n,z,z₁,z₂,nw,ni,zv,old,uniq₁ ▸ im,uniq₂ ▸ im',ne,
      Q,G,r,b,b',diag,corr,play,atom,nz,nt⟩
  exact .inl ⟨oldYes,pos⟩

#print axioms gh_swallow_read
end UltimateL.Intro.RankMarker
