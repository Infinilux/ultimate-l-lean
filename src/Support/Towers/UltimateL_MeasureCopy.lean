import UltimateL_MeasureWindow
import UltimateL_CaptureCut
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # Transporting a measure through a full copy of a rank cut. -/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim
universe u
variable {M : Structure.{u}} {θ A μ U : M.Domain} (z : M.Models ZF)
local notation "K" => ZF.modelsKP z
local notation "I" => kp_pair_l (ZF.modelsKP z)


open YesMetaZFC.Model.Forcing.Internal
universe v
variable {N : Structure.{v}} {W : N.Domain} {c : M.Domain → N.Domain}
    (zn : N.Models ZF) (w : Window M A) (tr : N.TransitiveSet W)
    (closed : ∀ a, N.mem a W → ∀ q, N.MemberSubset q a → N.mem q W)
    (image : ∀ y, N.mem y W ↔ ∃ x, M.mem x A ∧ c x = y)
    (mem : ∀ {x y}, M.mem x A → M.mem y A → (N.mem (c x) (c y) ↔ M.mem x y))
    (inj : ∀ {x y}, M.mem x A → M.mem y A → c x = c y → x = y)

include z w tr closed image mem in
theorem copy_window : Window N W := by
  have toW {x : M.Domain} (xa : M.mem x A) : N.mem (c x) W := (image _).mpr ⟨x,xa,rfl⟩
  have copy {x y : M.Domain} (xa : M.mem x A) (ya : M.mem y A) :
      N.MemberSubset (c x) (c y) ↔ M.MemberSubset x y := by
    constructor
    · intro sub t tx
      have ta := w.transitive _ xa _ tx
      exact (mem ta ya).mp (sub _ ((mem ta xa).mpr tx))
    · intro sub u ux
      obtain ⟨t,ta,rfl⟩ := (image _).mp (tr _ (toW xa) _ ux)
      exact (mem ta ya).mpr (sub _ ((mem ta xa).mp ux))
  refine ⟨tr,fun {_ _} h s => closed _ h _ s,?_,?_⟩
  · intro l p lw pow
    obtain ⟨x,xa,rfl⟩ := (image _).mp lw
    obtain ⟨D,pd⟩ := ZF.exists_powerSet z x
    have da := w.power xa pd
    refine closed _ (toW da) _ ?_
    intro y yp
    have sub := (pow y).mp yp
    obtain ⟨b,ba,rfl⟩ := (image _).mp (closed _ lw _ sub)
    exact (mem ba da).mpr ((pd _).mpr ((copy ba xa).mp sub))
  · intro l r lw rw
    obtain ⟨x,xa,rfl⟩ := (image _).mp lw
    obtain ⟨y,ya,rfl⟩ := (image _).mp rw
    obtain ⟨b,ba,xb,yb⟩ := w.joint xa ya
    exact ⟨c b,toW ba,(copy xa ba).mpr xb,(copy ya ba).mpr yb⟩

include z zn w tr closed image mem in
theorem copy_measure (ma : M.mem μ A) (p : Measure M μ U) : Measure N (c μ) (c U) := by
  have ua := filter_mem z w ma p.ultra.1
  have cut := copy_window z w tr closed image mem
  let ne : Nonempty {x // M.mem x A} := ⟨⟨μ,ma⟩⟩
  let nw : Nonempty {x // N.mem x W} := ⟨⟨c μ,(image _).mpr ⟨μ,ma,rfl⟩⟩⟩
  let a := rt_model_l A ne
  let b := rt_model_l W nw
  let f : a.Domain → b.Domain := fun x => ⟨c x.val,(image _).mpr ⟨x.val,x.property,rfl⟩⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,xa,eq⟩ := (image _).mp y.property
    exact ⟨⟨x,xa⟩,Subtype.ext eq⟩
  let m : a.Domain := ⟨μ,ma⟩
  let u : a.Domain := ⟨U,ua⟩
  let ρ : Env a 2 := ⟨push m (fun _ => u),fun _ => m⟩
  have truth := (hasMeasure_sat_l (rt_model_ext_l z.1 w.transitive ne) ρ .newest (.bound 1)).mpr
    (has_measure.mpr ((measure_iff z w ne m u).mpr p))
  exact (measure_iff zn cut nw (f m) (f u)).mp (has_measure.mp
    ((hasMeasure_sat_l (rt_model_ext_l zn.1 tr nw) (image_env_l f ρ) .newest (.bound 1)).mp
      ((formula_image_l (M := a) (N := b) f onto
        (fun x y => (mem x.property y.property).symm) _ ρ).mp truth)))

set_predicate Higher / higher_m (δ d μ) in M :=
  ⟪μ ∈ δ ∧ d ∈ μ ∧ ∃ U, HasMeasure(μ,U)⟫
set_predicate Between / between_m (δ d) in M :=
  ⟪∃ μ, Higher(δ,d,μ)⟫

include z zn in
theorem reflect_measure {δ d : M.Domain} {j : M.Domain → N.Domain}
    (pe : CaptureModel.Elementary M N j) {ν F : N.Domain}
    (h : Measure N ν F) (lt : N.mem ν (j δ)) (gt : N.mem (j d) ν) :
    ∃ μ U, M.mem μ δ ∧ M.mem d μ ∧ Measure M μ U := by
  let φ : Formula 1 2 := between_m .newest (.bound 1)
  let ρ : Env M 2 := ⟨push δ (fun _ => d),fun _ => δ⟩
  let τ : Env N 2 := ⟨fun i => j (ρ.bound i),fun _ => j δ⟩
  have b : Between (M := N) (j δ) (j d) := ⟨ν,lt,gt,F,has_measure.mpr h⟩
  have t := (between_sat_l zn.1 τ .newest (.bound 1)).mpr b
  obtain ⟨a,aa,da,u,ua⟩ := (between_sat_l z.1 ρ .newest (.bound 1)).mp
    ((pe φ (by simp -implicitDefEqProofs [φ]) ρ τ (fun _ => rfl)).mp t)
  exact ⟨a,u,aa,da,has_measure.mp ua⟩

include z w in
/-- Existence of a higher measurable is witnessed inside X; no assumption
that the particular ground witness belongs to X is needed. -/
theorem old_measure {δ d X : M.Domain} {r : M.Domain → M.Domain → Prop}
    (elem : Elem M r A X) (dx : M.mem d X) (δx : M.mem δ X)
    (ex : ∃ μ U, M.mem μ δ ∧ M.mem d μ ∧ Measure M μ U) :
    ∃ μ U, M.mem μ X ∧ M.mem U X ∧ M.mem μ δ ∧ M.mem d μ ∧ Measure M μ U := by
  let ne : Nonempty {x // M.mem x A} := ⟨⟨δ,elem.1 _ δx⟩⟩
  let B := rt_model_l A ne
  have ext := rt_model_ext_l z.1 w.transitive ne
  let a : B.Domain := ⟨δ,elem.1 _ δx⟩
  let b : B.Domain := ⟨d,elem.1 _ dx⟩
  let ρ : Env B 2 := ⟨push a (fun _ => b),fun _ => a⟩
  let φ : Formula 1 3 := higher_m (.bound 1) (.bound 2) .newest
  have read q : Formula.satisfies (ρ.push q) φ ↔ Higher (M := B) a b q :=
    higher_sat_l ext ..
  obtain ⟨m,u,md,dm,h⟩ := ex
  let p : B.Domain := ⟨m,w.transitive _ a.property _ md⟩
  let q : B.Domain := ⟨u,filter_mem z w p.property h.ultra.1⟩
  obtain ⟨t,tx,ht⟩ := elem.witness (rt_presents ne) φ (by simp -implicitDefEqProofs [φ]) ρ
    (fun i => Fin.cases (motive := fun i => M.mem (ρ.bound i).val X) δx (fun _ => dx) i)
    ⟨p,(read p).mpr ⟨md,dm,q,has_measure.mpr ((measure_iff z w ne p q).mpr h)⟩⟩
  obtain ⟨td,dt,y,hy⟩ := (read t).mp ht
  let ψ : Formula 1 2 := hasMeasure_m (.bound 1) .newest
  let η : Env B 1 := ⟨fun _ => t,fun _ => t⟩
  have why g : Formula.satisfies (η.push g) ψ ↔ HasMeasure (M := B) t g :=
    hasMeasure_sat_l ext ..
  obtain ⟨g,gx,hg⟩ := elem.witness (rt_presents ne) ψ (by simp -implicitDefEqProofs [ψ]) η
    (fun _ => tx) ⟨y,(why y).mpr hy⟩
  exact ⟨t.val,g.val,tx,gx,td,dt,(measure_iff z w ne t g).mp (has_measure.mp ((why g).mp hg))⟩

end UltimateL.MeasureStep
