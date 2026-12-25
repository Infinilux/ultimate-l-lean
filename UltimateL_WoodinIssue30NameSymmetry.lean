import UltimateL_WoodinIssue30StarName
/-!
# Homogeneity for the ordinary symmetric name

This form is for arbitrary fixed ground checks and the single R* term.
It does not fix arbitrary names for parameters born at bounded stages.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}


variable {o r s : M.Domain}
variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (empty : ∀ x, ¬ M.mem x o) (star : StarName Z w o δ P r)
include L hw od empty star

theorem StarName.fixed (auto : Aut_d M P R P F) : Nmap_d M F r r := by
  obtain ⟨r',image⟩ := nmap_exists_l M Z F r
  have fixed {κ s} (kd : M.mem κ δ) (card : M.IsCardinal I κ)
      (part : Piece Z w o κ s) : Nmap_d M F s s := by
    obtain ⟨A,B,S,st,_,rn⟩ := part
    exact fix_reals Z L hw od ((as_standard Z).mp st) card kd auto empty rn
  have eq : r' = r := Z.1.eq_of_same_members r' r (fun v => by
    rw [nmap_mem_l M Z.1 (check_ind_l M Z) image]
    constructor
    · rintro ⟨a,p,c,q,⟨d,pair,hd⟩,ac,pq,vpair⟩
      obtain ⟨κ,kd,card,s,part,ds⟩ := (star.2 d).mp hd
      exact (star.2 v).mpr ⟨κ,kd,card,s,part,
        (nmap_mem_l M Z.1 (check_ind_l M Z) (fixed kd card part) v).mpr
          ⟨a,p,c,q,⟨d,pair,ds⟩,ac,pq,vpair⟩⟩
    · intro hv
      obtain ⟨κ,kd,card,s,part,vs⟩ := (star.2 v).mp hv
      obtain ⟨a,p,c,q,⟨d,pair,ds⟩,ac,pq,vpair⟩ :=
        (nmap_mem_l M Z.1 (check_ind_l M Z) (fixed kd card part) v).mp vs
      exact ⟨a,p,c,q,⟨d,pair,(star.2 d).mpr ⟨κ,kd,card,s,part,ds⟩⟩,ac,pq,vpair⟩)
  exact eq ▸ image

theorem StarName.top_force {l n : Nat} (φ : Formula l n) (closed : φ.FreeClosed) (ρ : Env M n)
    (params : ∀ i, ρ.bound i = r ∨ ∃ x, Check_d M o x (ρ.bound i))
    (p) (hp : M.mem p P) :
    Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ o := by
  have ho := empty_mem Z L hw empty
  have names i : Name_d M P (ρ.bound i) := (params i).elim (fun eq => eq.symm ▸ star.1)
    (fun ⟨_,check⟩ => check_name_l M (check_range_l M Z) ho check)
  have regular := forces_closed_regular_l (Levy.poset Z L) Z φ closed ρ names
  have nz {q} (hq : M.mem q P) : q ≠ P := fun eq => KP.mem_irrefl_d k P (eq ▸ hq)
  have po := (L.order p o).mpr ⟨hp,ho,fun i hi => (empty i hi).elim⟩
  refine ⟨fun forced => regular.2 o ho (nz ho) fun q hq => ?_,regular.1 o p ho ⟨hp,nz hp,po⟩⟩
  obtain ⟨F,s,auto,ps,v,vs,vq⟩ := Levy.weaklyHomogeneous Z L hw od p q hp (nz hp) hq.1 hq.2.1
  have move i : Nmap_d M F (ρ.bound i) (ρ.bound i) :=
    (params i).elim (fun eq => eq.symm ▸ StarName.fixed Z L hw od empty star auto)
      (fun ⟨_,check⟩ => aut_check_fixed_l Z auto (fix_empty Z L hw empty auto) check)
  have transported := (aut_forces_closed_l Z auto φ closed ρ ρ names move ps).mp forced
  exact ⟨v,⟨vs.1,vs.2.1,vq⟩,regular.1 s v (auto.domain p s ps).2 vs transported⟩

theorem StarName.top_truth {G} (gen : Generic_d M P R P G)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env M n)
    (params : ∀ i, ρ.bound i = r ∨ ∃ x, Check_d M o x (ρ.bound i))
    (η : Env (extension_l M Z P R P G) n)
    (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    Forces_d M P R P φ ρ o ↔ Formula.satisfies η φ := by
  have truth := forcing_closed_truth_l Z (Levy.poset Z L) gen φ closed ρ η values
  constructor
  · intro forced
    obtain ⟨p,hp⟩ := gen.inhabited
    exact truth.mp ⟨p,hp,(StarName.top_force Z L hw od empty star φ closed ρ params p
      (gen.proper p hp).1).mpr forced⟩
  · intro valid
    obtain ⟨p,hp,forced⟩ := truth.mpr valid
    exact (StarName.top_force Z L hw od empty star φ closed ρ params p
      (gen.proper p hp).1).mp forced

#print axioms StarName.fixed
#print axioms StarName.top_force
#print axioms StarName.top_truth
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
