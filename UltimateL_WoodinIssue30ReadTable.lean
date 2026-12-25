import UltimateL_WoodinIssue30NameTables
/-!
# Steel 6.5: the same bounded stages, now read as subsets of the old square
-/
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

def Table (e : FullMap N M) (A : N.Domain) (G : N.Domain → Prop) (x : M.Domain) :=
  ∃ F, ∀ d, N.mem d A → (M.mem (e.map d) x ↔ ∃ c, G c ∧ Rd_entry_d (M:=N) d c F)

theorem product_unique (K : N.Models KP) {A B D E : N.Domain}
    (p : N.IsCartesianProduct J₀ D A B) (q : N.IsCartesianProduct J₀ E A B) : D = E :=
  K.1.eq_of_same_members D E (fun v => (p v).trans (q v).symm)

theorem Table.digits (e : FullMap N M) (ext : Extensional M) (K : N.Models KP)
    {w Q a τ D F : N.Domain} {G : N.Domain → Prop} (prod : N.IsCartesianProduct J₀ D w w)
    (g : ∀ c, G c → N.mem c Q)
    (read : ∀ d, N.mem d D → ∀ c, N.mem c Q →
      (Rd_entry_d (M:=N) d c F ↔ AcceptSet (M:=N) a τ d c)) (x : M.Domain) :
    (∀ d, N.mem d D → (M.mem (e.map d) x ↔ ∃ c, G c ∧ Rd_entry_d (M:=N) d c F)) ↔
    (∀ i, N.mem i w → ∀ j, N.mem j w →
      (Rd_entry_d (M:=M) (e.map i) (e.map j) x ↔ ∃ c, G c ∧ Accept (M:=N) a τ i j c)) := by
  have point d i j (pair : KPair_d N d i j) (dd : N.mem d D) :
      ((M.mem (e.map d) x ↔ ∃ c, G c ∧ Rd_entry_d (M:=N) d c F) ↔
       (Rd_entry_d (M:=M) (e.map i) (e.map j) x ↔ ∃ c, G c ∧ Accept (M:=N) a τ i j c)) := by
    have lifted := image_kpair_l e.map e.full pair
    have eq : M.mem (e.map d) x ↔ Rd_entry_d (M:=M) (e.map i) (e.map j) x := by
      refine ⟨fun h => ⟨_,lifted,h⟩,?_⟩
      rintro ⟨p,h,px⟩
      exact kpair_unique_l M ext h lifted ▸ px
    rw [eq]
    apply iff_congr Iff.rfl
    refine exists_congr fun c => and_congr_right fun gc => (read d dd c (g c gc)).trans ?_
    constructor
    · rintro ⟨t,dt,v,tc,h⟩
      exact ⟨d,t,v,pair,dt,tc,h⟩
    · rintro ⟨d',t,v,pair',dt,tc,h⟩
      obtain rfl := J₀.unique pair pair'
      exact ⟨t,dt,v,tc,h⟩
  constructor
  · intro law i iw j jw
    obtain ⟨d,pair⟩ := J₀.total i j
    have dd := (prod d).mpr ⟨i,iw,j,jw,pair⟩
    exact (point d i j pair dd).mp (law d dd)
  · intro law d dd
    obtain ⟨i,iw,j,jw,pair⟩ := (prod d).mp dd
    exact (point d i j pair dd).mpr (law i iw j jw)

#print axioms Table.digits
end UltimateL.Intro.WeakCollapse.Steel66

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

def lowFilter (u : s.stages.Stage) (c : D.left.Domain) :=
  M.mem c.val s.G ∧ D.left.mem c u.Q

theorem low_generic (u : s.stages.Stage) :
    Generic_d D.left u.Q u.R u.Q (s.lowFilter u) := by
  have same : s.lowFilter u = fun c => TraceFilter C w V X s.π c ∧ D.left.mem c u.Q :=
    funext fun c => propext (and_congr (s.selected c) Iff.rfl)
  exact same.symm ▸ u.generic

def ByTable (x : M.Domain) : Prop :=
  ∃ (u : s.stages.Stage) (A : D.left.Domain),
    D.left.IsCartesianProduct (kp_pair_l s.native) A D.wLeft D.wLeft ∧
    Table D.groundMap A (s.lowFilter u) x

theorem table_iff (test : tableQ ∈ Φ) (x : M.Domain) : s.CheckReal x ↔ s.ByTable x := by
  constructor
  · rintro ⟨u,a,J,τ,_,_,aq,_,_,_,reads⟩
    obtain ⟨A,prod,forward,_⟩ := s.ground.tables (C:=C) test s.native D.wLeft u.Q a aq
    obtain ⟨F,read⟩ := forward τ
    refine ⟨u,A,prod,F,(Table.digits D.groundMap Z.1 s.native (G:=s.lowFilter u) prod
      (fun _ h => h.2) read x).mpr ?_⟩
    intro i iw j jw
    exact (reads i iw j jw).trans (exists_congr fun _ => and_assoc.symm)
  · rintro ⟨u,A,prod,F,reads⟩
    obtain ⟨a,ag⟩ := (s.low_generic u).inhabited
    obtain ⟨B,prod',_,back⟩ := s.ground.tables (C:=C) test s.native D.wLeft u.Q a ag.2
    obtain rfl := product_unique s.native prod prod'
    obtain ⟨τ,bd,valid,read⟩ := back F
    have law := (Table.digits D.groundMap Z.1 s.native (G:=s.lowFilter u) prod
      (fun _ h => h.2) read x).mp reads
    refine ⟨u,a,A,τ,s.low_generic u,ag.1,ag.2,prod,bd,valid,?_⟩
    intro i iw j jw
    exact (law i iw j jw).trans (exists_congr fun _ => and_assoc)
end SmallFactor
#print axioms SmallFactor.table_iff
end UltimateL.Intro.WeakCollapse.Steel66
