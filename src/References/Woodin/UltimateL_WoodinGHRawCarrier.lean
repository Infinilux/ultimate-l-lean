import UltimateL_WoodinGHSeedTest
import UltimateL_WoodinHCAnchorChart

/-! Read the existential real-seed test and the ordinal definition
on the actual collapse. Neither a seed name nor an anchoring diagram
for the seed is part of the input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z

private theorem gh_native_defined {Y x : M.Domain} (tr : M.TransitiveSet Y) (hx : M.mem x Y) :
    let L := rt_model_l Y ⟨⟨x,hx⟩⟩
    let a : L.Domain := ⟨x,hx⟩
    (∃ φ : Formula 1 2, φ.FreeClosed ∧
      Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env L 1) (gh_raw_od_m φ)) ↔
        DefinedOn (M := M) Y x := by
  let ny : Nonempty {v // M.mem v Y} := ⟨⟨x,hx⟩⟩
  let L := rt_model_l Y ny
  let a : L.Domain := ⟨x,hx⟩
  have ext := rt_model_ext_l Z.1 tr ny
  have ord (q : L.Domain) :
      Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) ↔
        M.IsOrdinal q.val := by
    let ρ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
    exact (rt_model_delta_l tr ny (KP.ord0_delta_l .newest) ρ).trans
      (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ) .newest)
  have sat (φ : Formula 1 2) (cl : φ.FreeClosed) (q y : L.Domain) z :=
    sc_relative_sat_l tr ny φ cl
      (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env L 2)
      (((⟨fun i => [q.val,z].get i,fun _ => q.val⟩ : Env M 2).push y.val).push Y)
      .newest (fun i => .bound i.succ.castSucc) rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have same (y : L.Domain) : L.SameMembers y a ↔ y.val = x :=
    ⟨fun h => congrArg Subtype.val (ext.eq_of_same_members y a h),
      fun h => by rw [show y = a from Subtype.ext h]; exact fun _ => Iff.rfl⟩
  constructor
  · rintro ⟨φ,cl,raw⟩
    obtain ⟨q,oq,law⟩ := (gh_raw_od_model_truth L a φ cl).mp raw
    exact ⟨hx,q.val,(ord q).mp oq,q.property,φ,cl,fun y hy z =>
      (sat φ cl q ⟨y,hy⟩ z).trans ((law _).trans (same _))⟩
  · rintro ⟨_,q,oq,qY,φ,cl,law⟩
    let t : L.Domain := ⟨q,qY⟩
    exact ⟨φ,cl,(gh_raw_od_model_truth L a φ cl).mpr ⟨t,(ord t).mpr oq,fun y =>
      (sat φ cl t y q).symm.trans ((law y.val y.property q).trans (same y).symm)⟩⟩

variable (p : GhNameQueryData Z) {Y F : M.Domain}
    (wf : Wc_map_d p.R p.P Y F)
    (congr : ∀ a b, M.mem a p.R → M.mem b p.R → GhPredEq p.R p.P a b →
      ∀ c, M.mem c p.R → Rd_entry_d a c p.P → Rd_entry_d b c p.P)
include wf congr

theorem gh_carrier_read (a : p.raw.Domain) {x : M.Domain} (ax : Rd_entry_d a.val x F)
    (φ : Formula 1 1) :
    let L := rt_model_l Y ⟨⟨x,(wf.function.bound_l ax).2⟩⟩
    let b : L.Domain := ⟨x,(wf.function.bound_l ax).2⟩
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) φ ↔
      Formula.satisfies (⟨fun _ => b,fun _ => b⟩ : Env L 1) φ := by
  let hx := (wf.function.bound_l ax).2
  let ny : Nonempty {y // M.mem y Y} := ⟨⟨x,hx⟩⟩
  let L := rt_model_l Y ny
  obtain ⟨j,edge,_,truth⟩ := collapse_formula Z p.hne wf congr ny
  have eq : j a = (⟨x,hx⟩ : L.Domain) :=
    Subtype.ext ((fn0_function_l (ZF.modelsKP Z) wf.function).1.2 _ _ _ (edge a) ax)
  let ρ : Env p.raw 1 := ⟨fun _ => a,fun _ => a⟩
  have h := truth φ ρ
  have move : image_env_l j ρ = (⟨fun _ => ⟨x,hx⟩,fun _ => ⟨x,hx⟩⟩ : Env L 1) :=
    Env.mk.injEq .. |>.mpr ⟨funext (fun _ => eq),funext (fun _ => eq)⟩
  rw [move] at h
  exact h

theorem gh_collapse_defined_iff (a : p.raw.Domain) {x : M.Domain}
    (ax : Rd_entry_d a.val x F) :
    RawDefinedAt Z (P := p.P) p.hne a ↔ DefinedOn (M := M) Y x := by
  refine (rawDefinedAt_iff_some_hc_sentence Z p.hne a).trans
    (Iff.trans ?_ (gh_native_defined Z wf.transitive (wf.function.bound_l ax).2))
  exact exists_congr fun φ => and_congr_right fun _ =>
    gh_carrier_read Z p wf congr a ax (gh_raw_od_m φ)

theorem gh_collapse_seed_iff (a : p.raw.Domain) (all : M.MemberSubset p.R Y) :
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (ghSomeSeed_m .newest) ↔
      ∃ A S, M.MemberSubset A p.R ∧ Seed (M := M) A p.R S ∧
        ∃ sy : M.mem S Y, GhReadyAt (M := M) S Y sy := by
  obtain ⟨x,hx,ax⟩ := wf.function.2.1 a.val a.property
  let ny : Nonempty {y // M.mem y Y} := ⟨⟨x,hx⟩⟩
  let d : (rt_model_l Y ny).Domain := ⟨x,hx⟩
  let η : Env (rt_model_l Y ny) 1 := ⟨fun _ => d,fun _ => d⟩
  exact (gh_carrier_read Z p wf congr a ax (ghSomeSeed_m .newest)).trans
    ((ghSomeSeed_sat_l (rt_model_ext_l Z.1 wf.transitive ny) η .newest).trans
      (gh_some_seed_iff Z p.real wf.transitive all ny d))

#print axioms gh_collapse_defined_iff
#print axioms gh_collapse_seed_iff
end UltimateL.Intro.RankMarker
