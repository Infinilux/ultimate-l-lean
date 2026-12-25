import UltimateL_WoodinIssue30RichGround
/-!
# Steel 6.5: actual bounded forcing over a full ZFC segment

Cut the order to its true square. The generic is the same restriction
of G, not a newly selected generic of the local model.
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

theorem Rich.down (z : N.Models ZFC) (kM : M.Models KP) {e : FullMap N M}
    (rich : Rich e) (Q : N.Domain) (R : M.Domain) {G : M.Domain → Prop}
    (O : Cond_order_d M (e.map Q) R (e.map Q))
    (g : Generic_d M (e.map Q) R (e.map Q) G) :
    ∃ S, Cond_order_d N Q S Q ∧ Generic_d N Q S Q (fun p => G (e.map p)) ∧
      ∀ p q, Entry_d N p q S ↔ N.mem p Q ∧ N.mem q Q ∧ Entry_d M (e.map p) (e.map q) R := by
  obtain ⟨S,ord⟩ := rich.order z kM Q R
  have proper p (h : G (e.map p)) : N.mem p Q ∧ p ≠ Q := by
    obtain ⟨pq,ne⟩ := g.proper _ h
    exact ⟨e.mem.mp pq,fun h => ne (congrArg e.map h)⟩
  refine ⟨S,⟨?_,?_,?_⟩,⟨proper,?_,?_,?_,?_⟩,ord⟩
  · intro p pq
    exact (ord p p).mpr ⟨pq,pq,O.refl _ (e.mem.mpr pq)⟩
  · intro a b c aq bq cq ab bc
    exact (ord a c).mpr ⟨aq,cq,O.trans _ _ _ (e.mem.mpr aq) (e.mem.mpr bq) (e.mem.mpr cq)
      ((ord a b).mp ab).2.2 ((ord b c).mp bc).2.2⟩
  · intro p pq e'
    exact e.inj (O.zero _ (e.mem.mpr pq) ((ord p Q).mp e').2.2)
  · obtain ⟨a,h⟩ := g.inhabited
    obtain ⟨p,_,rfl⟩ := (e.full Q a).mp (g.proper a h).1
    exact ⟨p,h⟩
  · intro a b h bq ab
    exact g.upward _ _ h (e.mem.mpr bq) ((ord a b).mp ab).2.2
  · intro a b ha hb
    obtain ⟨r,hr,ra,rb⟩ := g.directed _ _ ha hb
    obtain ⟨p,pq,rfl⟩ := (e.full Q r).mp (g.proper r hr).1
    exact ⟨p,hr,(ord p a).mpr ⟨pq,(proper a ha).1,ra⟩,
      (ord p b).mpr ⟨pq,(proper b hb).1,rb⟩⟩
  · intro p hp D dense
    have allD : Dense_d M (e.map Q) R (e.map Q) (fun q => M.mem q (e.map D)) (e.map p) := by
      rintro q ⟨hq,nq,qp⟩
      obtain ⟨a,aq,rfl⟩ := (e.full Q q).mp hq
      obtain ⟨r,⟨rq,nr,ra⟩,rd⟩ := dense a ⟨aq,fun h => nq (congrArg e.map h),
        (ord a p).mpr ⟨aq,(proper p hp).1,qp⟩⟩
      exact ⟨e.map r,⟨e.mem.mpr rq,fun h => nr (e.inj h),((ord r a).mp ra).2.2⟩,e.mem.mpr rd⟩
    obtain ⟨a,h,ad⟩ := g.meets _ hp _ allD
    obtain ⟨r,rd,rfl⟩ := (e.full D a).mp ad
    exact ⟨r,h,rd⟩

#print axioms Rich.down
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

variable (hw : M.IsOmega w) (q : OnStages Φ) (t u : s.stages.Stage)
  (ut : D.left.mem u.height t.height)

def localTower : (s.localGround hw q t).Domain := ⟨u.Q.val,(s.nested q t u ut).2⟩

def localFilter (p : (s.localGround hw q t).Domain) :=
  M.mem p.val s.G ∧ M.mem p.val u.Q.val

theorem local_generic :
    ∃ S, Cond_order_d (s.localGround hw q t) (s.localTower hw q t u ut) S (s.localTower hw q t u ut) ∧
      Generic_d (s.localGround hw q t) (s.localTower hw q t u ut) S (s.localTower hw q t u ut)
        (s.localFilter hw q t u) ∧
      ∀ p r, Entry_d (s.localGround hw q t) p r S ↔
        M.mem p.val u.Q.val ∧ M.mem r.val u.Q.val ∧
          Entry_d D.left ((s.levelMap hw q t).map p) ((s.levelMap hw q t).map r) u.R := by
  let G := fun c : D.left.Domain => M.mem c.val s.G ∧ D.left.mem c u.Q
  have same : G = fun c => TraceFilter C w V X s.π c ∧ D.left.mem c u.Q :=
    funext fun c => propext (and_congr (s.selected c) Iff.rfl)
  have g : Generic_d D.left u.Q u.R u.Q G := same.symm ▸ u.generic
  exact (s.level_rich hw q t).down (s.level_zfc hw q t) s.native
    (s.localTower hw q t u ut) u.R u.order.po g

end SmallFactor
#print axioms SmallFactor.local_generic
end UltimateL.Intro.WeakCollapse.Steel66
