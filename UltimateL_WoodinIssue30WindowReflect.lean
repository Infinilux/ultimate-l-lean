import UltimateL_WoodinIssue30WindowFormula
/-!
# A finite reflected layer of the original read model

The original read structure may sit as an inner model rather than
as an element of the extension. Reflection uses ZF, not Choice in
that read model. The receiving end gets a genuine full member map.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Window
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy Symmetric
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {n : Nat} {N : Structure.{0}}

include Z

theorem cover (l : List M.Domain) : ∃ A, ∀ x ∈ l, M.mem x A := by
  induction l with
  | nil =>
    obtain ⟨a,_⟩ := KP.exists_empty k
    exact ⟨a,by simp⟩
  | cons a l ih =>
    obtain ⟨B,h⟩ := ih
    obtain ⟨A,eq⟩ := KP.exists_insert k B a
    exact ⟨A,fun x hx => (eq x).mpr
      ((List.mem_cons.mp hx).elim (fun e => .inr e) (fun t => .inl (h x t)))⟩

theorem reflect (d : FullMap M N) {φ : Formula 1 n} (closed : φ.FreeClosed)
    (ρ : Env M n) (sat : Formula.satisfies ρ φ) :
    Formula.satisfies (image_env_l d.map ρ) (layer φ) := by
  obtain ⟨A,hA⟩ := cover Z (List.ofFn ρ.bound)
  obtain ⟨_,X,rank,_,ax,truth⟩ := ZF.lr_reflect_l I Z φ closed A
  have tr := v_transitive_l I rank
  have all (i) := tr A ax _ (hA (ρ.bound i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  refine (layer_sat _ _).mpr ⟨d.map X,image_transitive_l d.map d.full tr,fun i =>
    d.mem.mpr (all i),?_⟩
  have h := (delta0_image_l d.map d.inj d.full (lr_rel_delta_l φ .newest
    (fun i => .bound i.succ)) (ρ.push X)).mp ((truth ρ all).mp sat)
  have eq : image_env_l d.map (ρ.push X) = (image_env_l d.map ρ).push (d.map X) := by
    unfold image_env_l Env.push
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  exact eq ▸ h

theorem extract {φ : Formula 1 (n+1)} (closed : φ.FreeClosed)
    (ρ : Env M (n+1)) (sat : Formula.satisfies ρ (layer φ)) :
    ∃ (D : Structure.{0}) (d : FullMap D M) (θ : Env D (n+1)),
      Extensional D ∧ (∀ i, d.map (θ.bound i) = ρ.bound i) ∧ Formula.satisfies θ φ := by
  obtain ⟨X,tr,inside,truth⟩ := (layer_sat _ _).mp sat
  obtain ⟨c,R,S,members⟩ := smdl_membership_l I Z ⟨_,inside 0⟩
  let D := smdl_structure_l I (R:=R) S.2.1
  let d : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,smem_full_l I
    (show Smem_d I c X R from ⟨S,members⟩) tr⟩
  let θ : Env D (n+1) := ⟨fun i => ⟨ρ.bound i,inside i⟩,fun _ => ⟨ρ.bound 0,inside 0⟩⟩
  refine ⟨D,d,θ,⟨?_⟩,fun _ => rfl,?_⟩
  · intro a b ab
    apply d.inj
    apply Z.1.eq_of_same_members
    intro y
    exact (d.full a y).trans ((exists_congr fun x =>
      and_congr (ab x) Iff.rfl).trans (d.full b y).symm)
  · exact (lr_rel_decode_l I S members tr φ closed θ (ρ.push X) .newest
      (fun i => .bound i.succ) rfl (fun _ => rfl)).mp truth

theorem reflect_left (ψ : Rt_form_m 4) (L : List Request) (d : FullMap M N)
    (ρ : Env M 10) (h : Formula.satisfies ρ (fromLeft_m ψ)) :
    Formula.satisfies (image_env_l d.map ρ) (layer (contents ψ L)) :=
  reflect Z d (contents_closed ψ L) ρ ((contents_sat ψ L ρ).mpr
    ⟨fun s _ law => Z.2 s law,h⟩)

#print axioms reflect_left
#print axioms extract
end UltimateL.Intro.WeakCollapse.Steel66.Window
