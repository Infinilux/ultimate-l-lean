import UltimateL_WoodinIssue30RichStationary
import YesMetaZFC.Model.SetTheory.Reflection.RankImage
/-! # Full submodels preserve and reflect the tower extension relation. -/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K

open UltimateL.Sealing
namespace Rich
variable (z : N.Models ZFC) (km : M.Models KP) {e : FullMap N M}
local_alias "kN" => ZF.modelsKP (ZFC.models_zf_l z)
local_alias "iN" => kp_pair_l kN
local_alias "iM" => kp_pair_l km
variable {F A' B' S' w' V' : N.Domain}
include z km

omit z km in
theorem cap (e : FullMap N M) {a b c : N.Domain} (h : Sp_inter_d a b c) :
    Sp_inter_d (e.map a) (e.map b) (e.map c) := by
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := (e.full c t).mp ht
    exact ⟨e.mem.mpr ((h x).mp hx).1,e.mem.mpr ((h x).mp hx).2⟩
  · rintro ⟨hb,ha⟩
    obtain ⟨x,hx,rfl⟩ := (e.full b t).mp hb
    exact e.mem.mpr ((h x).mpr ⟨hx,e.mem.mp ha⟩)

theorem towerLe (e : FullMap N M) :
    Ft_le_d A' B' ↔ Ft_le_d (e.map A') (e.map B') := by
  constructor
  · rintro ⟨X,Y,ux,uy,yx,sub⟩
    refine ⟨_,_,un e ux,un e uy,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := (e.full Y a).mp ha
      exact e.mem.mpr (yx _ hb)
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := (e.full A' a).mp ha
      obtain ⟨c,hc,h⟩ := sub _ hb
      exact ⟨e.map c,e.mem.mpr hc,cap e h⟩
  · intro h
    obtainₛ X,ux := ⟪⋃ A'⟫
    obtainₛ Y,uy := ⟪⋃ B'⟫
    obtain ⟨sub,all⟩ := ft_le_read_l km.1 (un e ux) (un e uy) h
    refine ⟨X,Y,ux,uy,fun x hx => e.mem.mp (sub _ (e.mem.mpr hx)),?_⟩
    intro x hx
    obtain ⟨a,ha,ax⟩ := all _ (e.mem.mpr hx)
    obtain ⟨b,hb,rfl⟩ := (e.full B' a).mp ha
    exact ⟨b,hb,fun y => e.mem.symm.trans ((ax (e.map y)).trans (and_congr e.mem e.mem))⟩

end Rich
#print axioms Rich.towerLe
end UltimateL.Intro.WeakCollapse.Steel66
