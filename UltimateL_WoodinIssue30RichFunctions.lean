import UltimateL_WoodinIssue30ActualTowerReals
/-! # Small ZFC cuts have the same ground functions, countable sets and finite sequences. -/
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

theorem fn (e : FullMap N M) :
    N.IsSetFunctionFromTo iN F A' B' ↔ M.IsSetFunctionFromTo iM (e.map F) (e.map A') (e.map B') := by
  constructor
  · exact image_function_l e.map e.inj e.full
  intro h
  have tr a b := link_entry kN km.1 e a b F
  have total a (ha : N.mem a A') : ∃ b, N.mem b B' ∧ N.PairMember iN a b F := by
    obtain ⟨b,hb,ab⟩ := h.2.2 (e.map a) (e.mem.mpr ha)
    obtain ⟨d,hd,rfl⟩ := (e.full B' b).mp hb
    exact ⟨d,hd,(tr a d).mpr ab⟩
  refine ⟨⟨?_,?_⟩,?_,total⟩
  · intro p hp
    obtain ⟨a,b,pair⟩ := h.1.1 (e.map p) (e.mem.mpr hp)
    obtain ⟨x,y,xy,_,_⟩ := image_kpair_pull_l kN km.1 e.map e.inj e.full pair
    exact ⟨x,y,xy⟩
  · exact fun a b c ab ac =>
      e.inj (h.1.2 _ _ _ ((tr a b).mp ab) ((tr a c).mp ac))
  · intro a
    constructor
    · intro ha
      obtain ⟨b,_,ab⟩ := total a ha
      exact ⟨b,ab⟩
    · rintro ⟨b,ab⟩
      exact e.mem.mp (h.input_mem_of_pairMember ((tr a b).mp ab))

theorem fn_pull (r : Rich e) {f : M.Domain}
    (h : M.IsSetFunctionFromTo iM f (e.map A') (e.map B')) :
    ∃ g, e.map g = f ∧ N.IsSetFunctionFromTo iN g A' B' := by
  obtainₛ P,prod := ⟪A' × B'⟫ using iN
  have big := image_product_l (hEN:=km.1) (hPN:=KP.exists_pair km) e.map e.inj e.full prod
  have sub : M.MemberSubset f (e.map P) := by
    intro p hp
    obtain ⟨x,y,xy⟩ := h.1.1 p hp
    have edge : M.PairMember iM x y f := ⟨p,xy,hp⟩
    exact (big p).mpr ⟨x,h.input_mem_of_pairMember edge,y,h.output_mem_of_pairMember edge,xy⟩
  obtain ⟨g,rfl⟩ := r P f sub
  exact ⟨g,rfl,(fn z km e).mpr h⟩

theorem aleph (r : Rich e) :
    N.CardinalLessOrEqual iN A' w' ↔ M.CardinalLessOrEqual iM (e.map A') (e.map w') := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨e.map f,image_injection_l e.map e.inj e.full h⟩
  · rintro ⟨f,h⟩
    obtain ⟨g,rfl,fun'⟩ := r.fn_pull z km h.1
    have tr a b := link_entry kN km.1 e a b g
    exact ⟨g,fun',fun a b c ac bc => e.inj (h.2 _ _ _ ((tr a c).mp ac) ((tr b c).mp bc))⟩

theorem seq (r : Rich e) (h : Fseq_space_d iN w' A' S') :
    Fseq_space_d iM (e.map w') (e.map A') (e.map S') := by
  intro f
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := (e.full S' f).mp hf
    obtain ⟨n,hn,gg⟩ := (h g).mp hg
    exact ⟨e.map n,e.mem.mpr hn,(fn z km e).mp gg⟩
  · rintro ⟨n,hn,m⟩
    obtain ⟨a,ha,rfl⟩ := (e.full w' n).mp hn
    obtain ⟨g,rfl,gg⟩ := r.fn_pull z km m
    exact e.mem.mpr ((h g).mpr ⟨a,ha,gg⟩)

end Rich
#print axioms Rich.aleph
#print axioms Rich.seq
end UltimateL.Intro.WeakCollapse.Steel66
