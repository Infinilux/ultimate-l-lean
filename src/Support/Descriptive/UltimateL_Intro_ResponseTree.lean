import UltimateL_Intro_WeakCollapse
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.SetTheory.DependentChoice

/-!
# Banach–Mazur response trees inside arbitrary ZFC structures

A state s carries a nonempty open set {x | (s,x) ∈ F}. At s, a move can
shrink the current open set arbitrarily. The tree can respond by passing to
some successor state inside this smaller nonempty open. Its states can
include histories and auxiliary data, with no external coding of plays.
Maximal disjoint families of responses give the next dense level.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable {M : Structure.{u}} {w R A X τ f S F E r L : M.Domain}


set_predicate Shrinks / shrinks_m (F t s) in M :=
  ⟪∀ x, entry_sat_l(t,x,F) → entry_sat_l(s,x,F)⟫

set_predicate Plays / plays_m (F E s t) in M :=
  ⟪entry_sat_l(s,t,E) ∧ Shrinks(F,t,s)⟫

set_predicate Arena / arena_m (X τ S F E r) in M :=
  ⟪r ∈ S ∧ (∀ x, x ∈ X ↔ entry_sat_l(r,x,F)) ∧
    (∀ s ∈ S, ∃ U ∈ τ, (∃ x, x ∈ U) ∧ (∀ x, x ∈ U ↔ entry_sat_l(s,x,F))) ∧
    ∀ s ∈ S, ∀ U ∈ τ, (∃ x, x ∈ U) → (∀ x ∈ U, entry_sat_l(s,x,F)) →
      ∃ t ∈ S, Plays(F,E,s,t) ∧ (∀ x, entry_sat_l(t,x,F) → x ∈ U)⟫

set_predicate Level / level_m (τ S F L) in M :=
  ⟪L ⊆ S ∧
    (∀ s ∈ L, ∀ t ∈ L, ∀ x, entry_sat_l(s,x,F) → entry_sat_l(t,x,F) →
      Formula.satisfies_extensionalEq_iff_eq(s,t)) ∧
    ∀ U ∈ τ, ∀ x ∈ U, ∃ y ∈ U, ∃ s ∈ L, entry_sat_l(s,y,F)⟫

set_predicate NextLevel / nextLevel_m (F E L K) in M :=
  ⟪∀ t ∈ K, ∃ s ∈ L, Plays(F,E,s,t)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include C in
theorem order_exists (S F : M.Domain) :
    ∃ P, Cond_order_d M S P S ∧
      ∀ s t, Entry_d M s t P ↔ M.mem s S ∧ M.mem t S ∧ Shrinks (M := M) F s t := by
  obtainₛ P,_rel,read := ⟪s, t ∈ S | Shrinks(F,s,t)⟫ using I
  refine ⟨P,⟨?_,?_,?_⟩,read⟩
  · exact fun s hs => (read s s).mpr ⟨hs,hs,fun _ h => h⟩
  · intro a b d ha _ hd ab bd
    exact (read a d).mpr ⟨ha,hd,fun x h =>
      ((read b d).mp bd).2.2 x (((read a b).mp ab).2.2 x h)⟩
  · intro s _ z
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) S ((read s S).mp z).2.1).elim

section Frontier
variable (top : Topology (M := M) X τ) (arena : Arena (M := M) X τ S F E r)
include top arena

/-- Two states have a common refinement as opens iff they overlap.
The refining state need not be a successor of *both* states. -/
theorem overlaps {s t} (hs : M.mem s S) (ht : M.mem t S) :
    (∃ x, Entry_d M s x F ∧ Entry_d M t x F) ↔
      ∃ a, M.mem a S ∧ Shrinks (M := M) F a s ∧ Shrinks (M := M) F a t := by
  constructor
  · rintro ⟨x,sx,tx⟩
    obtain ⟨U,hU,_,u⟩ := arena.2.2.1 s hs
    obtain ⟨V,hV,_,v⟩ := arena.2.2.1 t ht
    obtain ⟨W,hW,both⟩ := top.1.2.2 U hU V hV
    have xy y hy := (both y (top.1.2.1 W hW y hy)).mp hy
    have hx := top.1.2.1 U hU x ((u x).mpr sx)
    have hw := (both x hx).mpr ⟨(u x).mpr sx,(v x).mpr tx⟩
    obtain ⟨a,ha,_,z⟩ := arena.2.2.2 s hs W hW ⟨x,hw⟩ (fun y hy => (u y).mp (xy y hy).1)
    exact ⟨a,ha,fun y hy => (u y).mp (xy y (z y hy)).1,fun y hy => (v y).mp (xy y (z y hy)).2⟩
  · rintro ⟨a,ha,sa,ta⟩
    obtain ⟨U,_,⟨x,hx⟩,u⟩ := arena.2.2.1 a ha
    exact ⟨x,sa x ((u x).mp hx),ta x ((u x).mp hx)⟩

include C in
theorem next_exists (l : Level (M := M) τ S F L) :
    ∃ K, Level (M := M) τ S F K ∧ NextLevel (M := M) F E L K := by
  obtain ⟨P,ord,rd⟩ := order_exists C S F
  have nz s (hs : M.mem s S) : s ≠ S :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) S (eq ▸ hs)
  obtainₛ D,step := ⟪t ∈ S | ∃ s ∈ L, Plays(F,E,s,t)⟫
  obtain ⟨K,sub,ant,maximal⟩ := antichain_subset_l C ord D
  refine ⟨K,⟨fun t ht => (ant.1 t ht).1,?_,?_⟩,fun t ht => ((step t).mp (sub t ht)).2⟩
  · intro s hs t ht x sx tx
    have sS := (ant.1 s hs).1
    have tS := (ant.1 t ht).1
    obtain ⟨a,ha,sa,ta⟩ := (overlaps top arena sS tS).mp ⟨x,sx,tx⟩
    exact ant.2 s t hs ht ⟨a,⟨ha,nz a ha,(rd a s).mpr ⟨ha,sS,sa⟩⟩,(rd a t).mpr ⟨ha,tS,ta⟩⟩
  · intro U hU x hx
    obtain ⟨y,hy,s,hs,sy⟩ := l.2.2 U hU x hx
    obtain ⟨V,hV,_,v⟩ := arena.2.2.1 s (l.1 s hs)
    obtain ⟨W,hW,both⟩ := top.1.2.2 U hU V hV
    have xy z hz := (both z (top.1.2.1 W hW z hz)).mp hz
    have yw := (both y (top.1.2.1 U hU y hy)).mpr ⟨hy,(v y).mpr sy⟩
    obtain ⟨t,ht,st,b⟩ := arena.2.2.2 s (l.1 s hs) W hW ⟨y,yw⟩ (fun z hz => (v z).mp (xy z hz).2)
    obtain ⟨a,ha,k,hk,ka⟩ := maximal t ((step t).mpr ⟨ht,s,hs,st⟩) ht (nz t ht)
    obtain ⟨z,tz,az⟩ := (overlaps top arena ht (ant.1 a ha).1).mpr
      ⟨k,hk.1,((rd k t).mp hk.2.2).2.2,((rd k a).mp ka).2.2⟩
    exact ⟨z,(xy z (b z tz)).1,a,ha,az⟩



structure Levels (w τ S F E r T : M.Domain) : Prop where
  value : ∀ i, M.mem i w → ∃ L, Entry_d M i L T
  single : ∀ i L K, Entry_d M i L T → Entry_d M i K T → L = K
  frontier : ∀ i L, Entry_d M i L T → Level (M := M) τ S F L
  start : ∀ e, (∀ x, ¬ M.mem x e) → ∀ L, Entry_d M e L T → ∀ s, M.mem s L → s = r
  next : ∀ i j L K, M.SuccessorOf j i → Entry_d M i L T → Entry_d M j K T →
    NextLevel (M := M) F E L K

include C in
theorem levels_exists (hw : M.IsOmega w) :
    ∃ T, Levels (M := M) w τ S F E r T := by
  obtainₛ B,hB := ⟪L ∈ 𝒫(S) | Level(τ,S,F,L)⟫
  obtainₛ N,_rel,hN := ⟪L, K ∈ B | NextLevel(F,E,L,K)⟫ using I
  obtain ⟨L,hL⟩ := KP.exists_pair (ZF.modelsKP Z) r r
  have root s hs : s = r := ((hL s).mp hs).elim id id
  have sub s hs : M.mem s S := (root s hs).symm ▸ arena.1
  have h0 : M.mem L B := by
    apply (hB L).mpr
    refine ⟨sub,sub,fun s hs t ht _ _ _ => (root s hs).trans (root t ht).symm,?_⟩
    intro U hU x hx
    exact ⟨x,hx,r,(hL r).mpr (.inl rfl),(arena.2.1 x).mp (top.1.2.1 U hU x hx)⟩
  have serial l (hl : M.mem l B) : ∃ k, M.mem k B ∧ M.PairMember I l k N := by
    obtain ⟨k,g,e⟩ := next_exists C top arena ((hB l).mp hl).2
    have hk := (hB k).mpr ⟨g.1,g⟩
    exact ⟨k,hk,(hN l k).mpr ⟨hl,hk,e⟩⟩
  obtain ⟨T,fn,first,step⟩ := ZFC.dependent_choice_l I C hw h0 serial
  refine ⟨T,fun i => (fn.2.1 i).mp,fn.1.2,?_,?_,?_⟩
  · intro i K ik
    obtain ⟨k,hk,e⟩ := fn.2.2 i ((fn.2.1 i).mpr ⟨K,ik⟩)
    obtain rfl := fn.1.2 _ _ _ e ik
    exact ((hB _).mp hk).2
  · intro e he K ek
    obtain rfl := fn.1.2 _ _ _ (first e he) ek
    exact root
  · intro i j l k ij il jk
    exact ((hN l k).mp (step i j l k ij il jk)).2.2

end Frontier
end UltimateL.Intro.WeakCollapse
