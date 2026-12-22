import UltimateL_CaptureFixed
import UltimateL_PrelimCollapse

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open YesMetaZFC.SetTheory.LargeCardinal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {δ b θ E F V S : M.Domain} {j : M.Domain → N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ZN" => ZFC.models_zf_l CN
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

variable {s W' π σ : N.Domain} {c : M.Domain → N.Domain}

namespace CutCopy

private theorem raw_image (j : M.Domain → N.Domain) (onto : Function.Surjective j)
    (mem : ∀ a b, M.mem a b ↔ N.mem (j a) (j b)) (φ : Formula 0 n) (ρ : Env M n) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (image_env_l j ρ) φ := by
  induction φ <;> simp only [Definitional.Semantics.satisfies]
  case mem a b =>
    exact (mem (a.eval ρ) (b.eval ρ)).trans (by rw [eval_image_env_l,eval_image_env_l])
  case atom _ lt _ => exact (Nat.not_lt_zero _ lt).elim
  case neg _ ih => exact not_congr (ih ρ)
  case conj _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  case disj _ _ ih jh => exact or_congr (ih ρ) (jh ρ)
  case imp _ _ ih jh => exact imp_congr (ih ρ) (jh ρ)
  case iff _ _ ih jh => exact iff_congr (ih ρ) (jh ρ)
  case forallE _ ih =>
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := onto y
      simpa only [image_env_push_l] using (ih (ρ.push x)).mp (h x)
    · intro h x
      exact (ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using h (j x))
  case existsE _ ih =>
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨j x,by simpa only [image_env_push_l] using (ih (ρ.push x)).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,(ih (ρ.push x)).mpr (by simpa only [image_env_push_l] using hy)⟩

variable (d : CutCopy M N T j s W' π σ c)

def map (t : {x // M.mem x T}) : {y // N.mem y W'} := ⟨c t.val,d.inside t.property⟩

theorem elementary (nt : Nonempty {x // M.mem x T}) (nw : Nonempty {x // N.mem x W'}) :
    Pe_d (M := rt_model_l T nt) (N := rt_model_l W' nw) d.map := by
  intro n φ _ ρ
  have onto : Function.Surjective d.map := by
    intro y
    obtain ⟨x,xt,eq⟩ := (d.image _).mp y.property
    exact ⟨⟨x,xt⟩,Subtype.ext eq⟩
  exact (source_core_sat_l φ ρ).symm.trans
    ((raw_image (M := rt_model_l T nt) (N := rt_model_l W' nw) d.map onto
      (fun a b => (d.mem a.property b.property).symm) (source_core_l φ) ρ).trans
        (source_core_sat_l φ _))

include d
theorem ordinal (Z' : M.Models ZF) (ZN' : N.Models ZF)
    (_rank : V_d (kp_pair_l (ZF.modelsKP Z')) θ T)
    (xt : M.mem x T) (o : M.IsOrdinal x) : N.IsOrdinal (c x) := by
  let nt : Nonempty {x // M.mem x T} := ⟨⟨x,xt⟩⟩
  let nw : Nonempty {x // N.mem x W'} := ⟨⟨c x,d.inside xt⟩⟩
  let a : (rt_model_l T nt).Domain := ⟨x,xt⟩
  let ρ : Env (rt_model_l T nt) 1 := ⟨fun _ => a, fun _ => a⟩
  have sat := (Formula.satisfies_isOrdinal_iff ρ .newest).mpr (rt_ordinal_l d.source nt a o)
  have h := (d.elementary nt nw _ (by simp -implicitDefEqProofs) ρ).mp sat
  exact (rt_ordinal_iff_l d.collapse.transitive nw (ZF.modelsKP ZN') (d.map a)).mp
    ((Formula.satisfies_isOrdinal_iff (image_env_l (M := rt_model_l T nt)
      (N := rt_model_l W' nw) d.map ρ) .newest).mp h)

/-- Every ordinal in the copied window has size below j(δ). -/
theorem bound (h : Seed C CN δ T j s) (sc : Intro.SupercompactAt I δ)
    (rank : V_d I θ T) (xt : M.mem x T) (o : M.IsOrdinal x) : N.mem (c x) (j δ) := by
  have el : Elementary M N j := h.el
  have ord := (el.regular (ZF.modelsKP Z) (ZF.modelsKP ZN) (inaccessible C sc).1).isCardinal.1
  have ox := d.ordinal Z ZN rank xt o
  have no (sub : N.MemberSubset (j δ) (c x)) : False := by
    obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection ZN J
      (show N.MemberSubset (j δ) W' from fun t ht =>
        d.collapse.transitive _ (d.inside xt) _ (sub _ ht))
    obtain ⟨f,hf⟩ := Structure.Equinumerous.symm ZN J
      (show N.Equinumerous J s W' from ⟨π,d.collapse.iso.bijection_l (ZF.modelsKP ZN)⟩)
    exact h.small.2 (ZF.equinumerous_of_cardinalLessOrEqual ZN J h.small.1
      (ZF.exists_compositionInjection ZN J hg hf.1))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZN) ox ord with eq|lt|gt
  · exact (no (by rw [eq]; exact fun _ h => h)).elim
  · exact lt
  · exact (no (ox.transitive _ gt)).elim

theorem rank (Z' : M.Models ZF) (ZN' : N.Models ZF)
    (top : V_d (kp_pair_l (ZF.modelsKP Z')) θ T) (lim : M.IsLimitOrdinal θ)
    (xt : M.mem x T) (vt : M.mem V T)
    (rv : V_d (kp_pair_l (ZF.modelsKP Z')) x V) :
    V_d (kp_pair_l (ZF.modelsKP ZN')) (c x) (c V) := by
  let nt : Nonempty {x // M.mem x T} := ⟨⟨x,xt⟩⟩
  let nw : Nonempty {x // N.mem x W'} := ⟨⟨c x,d.inside xt⟩⟩
  let a : (rt_model_l T nt).Domain := ⟨x,xt⟩
  let b : (rt_model_l T nt).Domain := ⟨V,vt⟩
  let ρ : Env (rt_model_l T nt) 2 := ⟨push b (fun _ => a),fun _ => a⟩
  let τ := image_env_l (M := rt_model_l T nt) (N := rt_model_l W' nw) d.map ρ
  have rel : Vr_d T x V := by
    obtain ⟨D,f,dt,ft,cert,_⟩ := vr_source_l Z' top lim
      (ZF.v_ordinal_height_l Z' top (v_ordinal_l _ rv) xt) rv
    exact ⟨D,f,dt,ft,fun t _ => cert t⟩
  have sat := (vr_sat_l (ZF.modelsKP Z') d.source nt ρ (.bound 1) .newest).mpr rel
  have h := (d.elementary nt nw _ (v_sigma_m_freeClosed _ _ rfl rfl) ρ).mp sat
  have out : Vr_d W' (c x) (c V) :=
    (vr_sat_l (ZF.modelsKP ZN') d.collapse.transitive nw τ (.bound 1) .newest).mp h
  obtain ⟨D,f,dw,_,read⟩ := out
  apply vc_sound_l (ZF.modelsKP ZN') (B := D) (F := f)
  intro t
  by_cases tw : N.mem t W'
  · exact read t tw
  have vac {a Y} (yw : N.mem Y W') : Vc_step_d a D f Y t := by
    refine ⟨fun ty => (tw (d.collapse.transitive _ yw _ ty)).elim,?_⟩
    rintro ⟨_,_,y,yd,_,ty⟩
    exact (tw (d.closed Z' ZN' top _ (d.collapse.transitive _ dw _ yd) _ ty)).elim
  have cert := read _ dw
  exact ⟨cert.1,cert.2.1,fun _ _ _ yd _ => vac (d.collapse.transitive _ dw _ yd),
    vac (d.inside vt)⟩

end CutCopy
end UltimateL.CaptureModel
