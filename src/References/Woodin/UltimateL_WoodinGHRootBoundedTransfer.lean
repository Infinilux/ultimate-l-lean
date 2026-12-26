import UltimateL_WoodinGHVoteRootCoherence

/-! Exact preservation of the original, bounded root formula. The
ordinal parameter itself must remain in the lower carrier; no uniqueness
or reflection premise is needed for the larger quantified decoder. -/
namespace UltimateL.Intro.RankMarker

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)

include Z in
theorem gh_native_root_bounded_transfer {T U x q : M.Domain}
    (tx : M.mem x T) (ux : M.mem x U)
    (tq : M.mem q T) (uq : M.mem q U)
    (trT : M.TransitiveSet T) (trU : M.TransitiveSet U)
    (sub : M.MemberSubset T U) (oq : M.IsOrdinal q)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (d : φ.IsDelta0)
    (up : ∀ y : (rt_model_l U ⟨⟨x,ux⟩⟩).Domain,
      let p : (rt_model_l U ⟨⟨x,ux⟩⟩).Domain := ⟨q,uq⟩
      Formula.satisfies (⟨Fin.cases y (fun _ => p),fun _ => p⟩ :
        Env (rt_model_l U ⟨⟨x,ux⟩⟩) 2) φ ↔ y.val = x) :
    GhNativeRootDecoder (M := M) T x φ := by
  let nT : Nonempty {a // M.mem a T} := ⟨⟨x,tx⟩⟩
  let nU : Nonempty {a // M.mem a U} := ⟨⟨x,ux⟩⟩
  let L := rt_model_l T nT
  let H := rt_model_l U nU
  let a : L.Domain := ⟨x,tx⟩
  let p : L.Domain := ⟨q,tq⟩
  let p' : H.Domain := ⟨q,uq⟩
  let σ : Env L 1 := ⟨fun _ => p,fun _ => p⟩
  have ord : Formula.satisfies σ (KP.ord0_m .newest) := by
    apply (rt_model_delta_l trT nT (KP.ord0_delta_l .newest) σ).mpr
    apply (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (fun z : L.Domain => z.val) σ) .newest).mpr
    change M.IsOrdinal q
    exact oq
  refine ⟨tx,(gh_raw_od_model_truth L a φ cl).mpr ⟨p,ord,?_⟩⟩
  intro y
  let y' : H.Domain := ⟨y.val,sub y.val y.property⟩
  let ρ : Env L 2 := ⟨Fin.cases y (fun _ => p),fun _ => p⟩
  let η : Env H 2 := ⟨Fin.cases y' (fun _ => p'),fun _ => p'⟩
  have envBound : (image_env_l Subtype.val ρ).bound = (image_env_l Subtype.val η).bound := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have sat := (rt_model_delta_l trT nT d ρ).trans
    ((Formula.closed_env_l _ cl envBound).trans (rt_model_delta_l trU nU d η).symm)
  have ext := rt_model_ext_l Z.1 trT nT
  exact sat.trans ((up y').trans
    ⟨fun h => by rw [show y = a from Subtype.ext h]; exact fun _ => Iff.rfl,
     fun h => congrArg Subtype.val (ext.eq_of_same_members y a h)⟩)

include Z in
/-- For an existential bounded root matrix, only the positive witness
for x must stay in the lower carrier. All candidate witnesses arising
below transfer upwards, so uniqueness cannot be lost. -/
theorem gh_native_root_exists_bounded_transfer {T U x q k : M.Domain}
    (tx : M.mem x T) (ux : M.mem x U)
    (tq : M.mem q T) (uq : M.mem q U)
    (tk : M.mem k T) (trT : M.TransitiveSet T) (trU : M.TransitiveSet U)
    (sub : M.MemberSubset T U) (oq : M.IsOrdinal q)
    (ψ : Formula 1 3) (pc : ψ.FreeClosed) (d : ψ.IsDelta0)
    (cl : (show Formula 1 2 from .existsE ψ).FreeClosed)
    (up : ∀ y : (rt_model_l U ⟨⟨x,ux⟩⟩).Domain,
      let p : (rt_model_l U ⟨⟨x,ux⟩⟩).Domain := ⟨q,uq⟩
      Formula.satisfies (⟨Fin.cases y (fun _ => p),fun _ => p⟩ :
        Env (rt_model_l U ⟨⟨x,ux⟩⟩) 2) (.existsE ψ) ↔ y.val = x)
    (hit : let H := rt_model_l U ⟨⟨x,ux⟩⟩
           let a : H.Domain := ⟨x,ux⟩
           let p : H.Domain := ⟨q,uq⟩
           let ρ : Env H 2 := ⟨Fin.cases a (fun _ => p),fun _ => p⟩
           Formula.satisfies (ρ.push ⟨k,sub k tk⟩) ψ) :
    GhNativeRootDecoder (M := M) T x (.existsE ψ) := by
  let nT : Nonempty {a // M.mem a T} := ⟨⟨x,tx⟩⟩
  let nU : Nonempty {a // M.mem a U} := ⟨⟨x,ux⟩⟩
  let L := rt_model_l T nT
  let H := rt_model_l U nU
  let a : L.Domain := ⟨x,tx⟩
  let p : L.Domain := ⟨q,tq⟩
  let p' : H.Domain := ⟨q,uq⟩
  let σ : Env L 1 := ⟨fun _ => p,fun _ => p⟩
  have ord : Formula.satisfies σ (KP.ord0_m .newest) := by
    apply (rt_model_delta_l trT nT (KP.ord0_delta_l .newest) σ).mpr
    apply (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (fun z : L.Domain => z.val) σ) .newest).mpr
    change M.IsOrdinal q
    exact oq
  refine ⟨tx,(gh_raw_od_model_truth L a (.existsE ψ) cl).mpr ⟨p,ord,?_⟩⟩
  intro y
  let y' : H.Domain := ⟨y.val,sub y.val y.property⟩
  let ρ : Env L 2 := ⟨Fin.cases y (fun _ => p),fun _ => p⟩
  let η : Env H 2 := ⟨Fin.cases y' (fun _ => p'),fun _ => p'⟩
  have witness (v : L.Domain) :
      Formula.satisfies (ρ.push v) ψ ↔
        Formula.satisfies (η.push (⟨v.val,sub v.val v.property⟩ : H.Domain)) ψ := by
    let v' : H.Domain := ⟨v.val,sub v.val v.property⟩
    have envBound : (image_env_l Subtype.val (ρ.push v)).bound =
        (image_env_l Subtype.val (η.push v')).bound := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun m => m.elim0) l) j) i
    exact (rt_model_delta_l trT nT d (ρ.push v)).trans
      ((Formula.closed_env_l _ pc envBound).trans (rt_model_delta_l trU nU d (η.push v')).symm)
  have ext := rt_model_ext_l Z.1 trT nT
  change Formula.satisfies ρ (.existsE ψ) ↔ L.SameMembers y a
  rw [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨v,hv⟩
    have out : Formula.satisfies η (.existsE ψ) :=
      (Formula.satisfies_exists_iff ..).mpr ⟨_,(witness v).mp hv⟩
    have eq : y = a := Subtype.ext ((up y').mp out)
    subst y
    exact fun _ => Iff.rfl
  · intro hy
    have eq : y = a := ext.eq_of_same_members y a hy
    refine ⟨⟨k,tk⟩,(witness ⟨k,tk⟩).mpr ?_⟩
    have ey : y' = (⟨x,ux⟩ : H.Domain) := Subtype.ext (congrArg (fun z : L.Domain => z.val) eq)
    simpa only [η,ey] using hit

#print axioms gh_native_root_exists_bounded_transfer
#print axioms gh_native_root_bounded_transfer
end UltimateL.Intro.RankMarker
