import UltimateL_WoodinIssue30ActualFullMatch
/-!
# Every bounded initial segment, not just the selected cofinal family

Regularity of the ordinary initial embedding is invoked in one genuine
ZFC level. The old table is restricted by its output domain only.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing

theorem back_prefix (hw : M.IsOmega w) (q : OnStages Φ)
    {α β P : D.left.Domain} {H : M.Domain}
    (front : s.Front β P H) (ab : D.left.mem α β) :
    ∃ A G, s.Front α A G ∧ (∀ d, M.mem d G ↔ M.mem d A.val ∧ M.mem d H) := by
  obtain ⟨u,bu⟩ := s.above_one front.1.1
  obtain ⟨t,ut⟩ := s.later u
  let L := s.localGround hw q t
  let z := ZFC.models_zf_l (s.level_zfc hw q t)
  let e := s.levelMap hw q t
  obtain ⟨b,K,Q,U,rfl,rfl,hi,gen⟩ := s.open_prefix hw q t u ut front.1 bu
  obtain ⟨a,ha,rfl⟩ := (e.full b α).mp ab
  have ob := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP z) s.native).mpr
    ((v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).mem front.1.1)
  obtain ⟨A,B,T,lo⟩ := levy_exists z (s.levelOmega hw q t) a
  obtain ⟨F,emb,graph⟩ := Levy.CheckedRows.initial_embedding (s.level_zfc hw q t)
    lo hi (ob.mem ha) (ob.transitive _ ha) (s.level_omega hw q t)
  have pulled := reg_generic_l (Levy.poset z lo) (Levy.poset z hi) z emb gen
    (emb.pull_inhabited_l (Levy.poset z lo) z gen)
  obtain ⟨G,cut⟩ := KP.intersection_exists_d k B.val H
  have eq : Pull_generic_d L F (fun p => M.mem p.val H) = (fun p => M.mem p.val G) := by
    funext p
    apply propext
    constructor
    · rintro ⟨r,pr,rh⟩
      obtain ⟨hp,rfl⟩ := (graph p r).mp pr
      exact (cut _).mpr ⟨hp,rh⟩
    · intro h
      obtain ⟨hp,ph⟩ := (cut _).mp h
      exact ⟨p,(graph _ _).mpr ⟨hp,rfl⟩,ph⟩
  rw [eq] at pulled
  have al := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).transitive _ front.1.1 _ ab
  have old := s.close_prefix hw q t al lo pulled (H:=G) (fun _ h => ((cut _).mp h).1)
  obtain ⟨r,table,law⟩ := front.2
  have sub := ((as_standard z).mpr lo).subset ((as_standard z).mpr hi) (ob.transitive _ ha)
  refine ⟨e.map B,G,⟨old,r,table,?_⟩,cut⟩
  intro d hd
  obtain ⟨x,hx,rfl⟩ := (e.full B d).mp hd
  exact (cut _).trans ((and_iff_right hx).trans (law _ (e.mem.mpr (sub _ hx))))

theorem FullMatch.all_prefixes {s : SmallFactor D Λ V b R ψ}
    {Q : D.right.Domain} {A B S : D.left.Domain} {G : M.Domain}
    (m : s.FullMatch Q A B S G) (hw : M.IsOmega w) (q : OnStages Φ)
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m)
    {α : D.left.Domain} (al : D.left.mem α s.stages.l) :
    ∃ P H, s.Front α P H ∧ (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) := by
  obtain ⟨x,hx⟩ := first_real Q act
  obtain ⟨_,_,_,ab,f,hcut,_⟩ := m.cofinal x hx α al
  obtain ⟨P,H,h,cut⟩ := s.back_prefix hw q f ab
  have sub := s.inside h f ab
  exact ⟨P,H,h,fun d => (cut d).trans (and_congr_right fun dp =>
    (hcut d).trans ⟨And.right,fun u => ⟨sub _ dp,u⟩⟩)⟩

end SmallFactor
#print axioms SmallFactor.back_prefix
#print axioms SmallFactor.FullMatch.all_prefixes
end UltimateL.Intro.WeakCollapse.Steel66
