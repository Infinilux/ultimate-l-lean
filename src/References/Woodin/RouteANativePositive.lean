import RouteAExistential
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
variable {U H T P Cs w Ops R h0 : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
variable (ut : M.TransitiveSet U) (nu : Nonempty {x // M.mem x U}) (nt : Nonempty {x // M.mem x T})
local_alias "A" => rt_model_l U nu
local_alias "B" => rt_model_l T nt
include sys ut

theorem native_positive {n m} (ψ : Formula 1 (n+m)) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
    (served : Served Cs w Ops R (rt_exists_m m ψ) ((rt_exists_closed_l ψ).mpr cl))
    (a : Env A n) (b : Env B n)
    (map : ∀ i,Rd_entry_d (a.bound i).val (b.bound i).val P) :
    Formula.satisfies a (rt_exists_m m ψ) → Formula.satisfies b (rt_exists_m m ψ) := by
  let aa := image_env_l (M := A) (N := M) (fun x => x.val) a
  let bb := image_env_l (M := B) (N := M) (fun x => x.val) b
  rintro yes
  obtain ⟨v,vu,h⟩ := (bounded_block_read ut nu ψ cl dl a aa (fun _ => rfl)).mp yes
  exact (bounded_block_read sys.tt nt ψ cl dl b bb (fun _ => rfl)).mpr
    (finite_positive_under_collapse Z sys ψ cl dl served aa bb map v vu h)

theorem native_literal {n} (ψ : Formula 1 n) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
    (served : Served Cs w Ops R ψ cl) (a : Env A n) (b : Env B n)
    (map : ∀ i,Rd_entry_d (a.bound i).val (b.bound i).val P) :
    Formula.satisfies a ψ ↔ Formula.satisfies b ψ :=
  (rt_model_delta_l ut nu dl a).trans ((ambient_delta Z sys ψ cl dl served
    (image_env_l (M := A) (N := M) (fun x => x.val) a)
    (image_env_l (M := B) (N := M) (fun x => x.val) b) map).trans (rt_model_delta_l sys.tt nt dl b).symm)

#print axioms native_positive
#print axioms native_literal
end UltimateL.RouteA
