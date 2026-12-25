import UltimateL_WoodinIssue30WindowReflect
/-!
# The signed question carries the actual bit of the old success set

Parameters [ω,S,R*,p,x,f,g,β,y]. Only the word space and the success
set are bound. Membership in that *same bound set* occurs inside the
scope of the witness, positively or negatively as specified.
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

def slot (i : Fin 8) : Fin 10 := ([0,2,3,4,5,6,7,8] : List (Fin 10)).get i

def args (i : Fin 10) : Term 11 :=
  .bound (([2,1,3,4,5,6,7,8,9,0] : List (Fin 11)).get i)

def insert (ρ : Env M 9) (words success : M.Domain) : Env M 10 :=
  ⟨fun i => [ρ.bound 0,words,ρ.bound 1,ρ.bound 2,ρ.bound 3,ρ.bound 4,
    ρ.bound 5,ρ.bound 6,ρ.bound 7,success].get i,ρ.free⟩

def same (ρ : Env M 9) (a : Env M 10) : Prop :=
  ∀ i : Fin 8, a.bound (slot i) = ρ.bound i.castSucc

theorem inserted (ρ : Env M 9) (a b : M.Domain) : same ρ (insert ρ a b) :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))

theorem same_eq {ρ : Env M 9} {a : Env M 10} (s : same ρ a) :
    a.bound = (insert ρ (a.bound 1) (a.bound 9)).bound :=
  funext (Fin.cases (s 0) (Fin.cases rfl (Fin.cases (s 1) (Fin.cases (s 2)
    (Fin.cases (s 3) (Fin.cases (s 4) (Fin.cases (s 5) (Fin.cases (s 6)
      (Fin.cases (s 7) (Fin.cases rfl (fun i => i.elim0)))))))))))

noncomputable def ask (ψ : Rt_form_m 4) (L : List Request) (b : Bool) : Formula 1 9 :=
  .existsE (.existsE (.conj ((layer (contents ψ L)).bind args)
    (if b then .mem (.bound 10) .newest else .neg (.mem (.bound 10) .newest))))

theorem ask_closed (ψ : Rt_form_m 4) (L : List Request) (b : Bool) :
    (ask ψ L b).FreeClosed := by
  refine ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed args
    (fun _ => rfl) _).mpr (layer_closed (contents_closed _ _)),?_⟩
  cases b <;> exact ⟨rfl,rfl⟩

theorem ask_sat (ψ : Rt_form_m 4) (L : List Request) (b : Bool) (ρ : Env M 9) :
    Formula.satisfies ρ (ask ψ L b) ↔
      ∃ words success, Formula.satisfies (insert ρ words success) (layer (contents ψ L)) ∧
        (M.mem (ρ.bound 8) success ↔ b = true) := by
  unfold ask
  simp only [Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_bind]
  refine exists_congr fun a => exists_congr fun z => and_congr ?_ ?_
  · apply Formula.closed_env_l _ (layer_closed (contents_closed ψ L))
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0)))))))))))
  · cases b <;> simp only [Bool.false_eq_true,↓reduceIte,
      Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,iff_false,iff_true] <;> exact Iff.rfl

variable {D : Structure.{0}}

theorem ask_of_original (z : D.Models ZF) (ψ : Rt_form_m 4) (L : List Request)
    (b : Bool) (ρ : Env M 9) (d : FullMap D M) (a : Env D 10)
    (old : Formula.satisfies a (fromLeft_m ψ)) (h : same ρ (image_env_l d.map a))
    (bit : M.mem (ρ.bound 8) (d.map (a.bound 9)) ↔ b = true) :
    Formula.satisfies ρ (ask ψ L b) := by
  apply (ask_sat ψ L b ρ).mpr
  refine ⟨d.map (a.bound 1),d.map (a.bound 9),?_,bit⟩
  exact (Formula.closed_env_l _ (layer_closed (contents_closed ψ L)) (same_eq h)).mp
    (reflect_left z ψ L d a old)

include Z in
theorem unpack (ψ : Rt_form_m 4) (L : List Request) (b : Bool) (ρ : Env M 9)
    (h : Formula.satisfies ρ (ask ψ L b)) :
    ∃ (D : Structure.{0}) (d : FullMap D M) (a : Env D 10),
      Extensional D ∧ Respects D L ∧ Formula.satisfies a (fromLeft_m ψ) ∧
      same ρ (image_env_l d.map a) ∧ (M.mem (ρ.bound 8) (d.map (a.bound 9)) ↔ b = true) := by
  obtain ⟨words,success,sat,bit⟩ := (ask_sat ψ L b ρ).mp h
  obtain ⟨D,d,a,ext,eq,inside⟩ := extract Z (contents_closed ψ L) _ sat
  obtain ⟨laws,old⟩ := (contents_sat ψ L a).mp inside
  refine ⟨D,d,a,ext,laws,old,fun i => (eq (slot i)).trans (inserted ρ words success i),?_⟩
  have id : d.map (a.bound 9) = success := eq 9
  rwa [id]

#print axioms ask_of_original
#print axioms unpack
#print axioms ask_sat
end UltimateL.Intro.WeakCollapse.Steel66.Window
