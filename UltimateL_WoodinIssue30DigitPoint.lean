import UltimateL_WoodinIssue30TowerReals
/-!
# Steel 6.5: every true coordinate is decided without raising support

The deciding set consists of a subset of the very same condition.
Consequently one bounded tower suffices for all coordinates.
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


section
variable (ext : Extensional M)

set_predicate DigitCut / digitCut_m (a f i j d) in M using ext :=
  ⟪∀ t, t ∈ d ↔ t ∈ a ∧ ∃ y, Rd_entry_d(t,y,f) ∧ Rd_entry_d(i,j,y)⟫

set_predicate Reads / reads_m (a U f i j d) in M using ext :=
  ⟪Ft_le_d(d,a) ∧ ∀ t ∈ d, ∃ y, Eval(U,f,t,y) ∧ Rd_entry_d(i,j,y)⟫

set_predicate AtomicRead / atomicRead_m (v:6) bound in M using ext :=
  ⟪Reads(v[0] ,v[1] ,v[2] ,v[3] ,v[4] ,v[5] )⟫
end

noncomputable def digitCut : UnarySchema 4 :=
  ⟨closedₛ digitCut_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩

noncomputable def digitQ : Lr_formula := ⟨6,atomicRead_m,atomicRead_m_freeClosed⟩
noncomputable def digitQuestions := digitQ :: asks digitCut

variable {i j : M.Domain}

theorem GroundRep.read_digit (r : GroundRep C w V X U a f) (v : Eval (M:=M) U f X x)
    (hd : Selected C w V X d) (ok : Reads (M:=M) a U f i j d) :
    Rd_entry_d (M:=M) i j x := by
  obtain ⟨P,t,up,tr,td⟩ := hd.2.2
  obtain ⟨y,⟨s,ts,sy⟩,ij⟩ := ok.2 t td
  have sub := (ft_le_read_l Z.1 up r.union ok.1).1
  obtain rfl := r.unique v ⟨s,tr.comp_l sub ts,sy⟩
  exact ij

theorem Prepared.write_digit (p : Prepared C w Λ V θ H b χ L B X) (left : MapOn X Φ π)
    (q : OnAtoms Φ) (digit : ∀ r ∈ digitQuestions, r ∈ Φ)
    (r : GroundRep C w V X U a f) (v : Eval (M:=M) U f X x)
    (ix : M.mem i X) (jx : M.mem j X) (h : Rd_entry_d (M:=M) i j x) :
    ∃ d, Selected C w V X d ∧ M.MemberSubset d a ∧ Reads (M:=M) a U f i j d := by
  have qs : ∀ t ∈ asks support, t ∈ Φ := fun t ht => q.filters t (by simp [filterQuestions,ht])
  have qm : ∀ t ∈ asks miss, t ∈ Φ := fun t ht => q.filters t (by simp [filterQuestions,ht])
  have qd : ∀ t ∈ asks digitCut, t ∈ Φ := fun t ht => digit t (List.mem_cons_of_mem _ ht)
  have ux := left.support_mem qs Z.1 r.chosen.1 r.union
  have uv := ft_support_rank_l I Z p.rank r.chosen.2.1.1.1 r.union
  let ρ : Env M 4 := ⟨fun k => [a,f,i,j].get k,fun _ => a⟩
  have inside : ∀ k, M.mem (ρ.bound k) X :=
    Fin.cases r.chosen.1 (Fin.cases r.inGraph (Fin.cases ix (Fin.cases jx (fun k => k.elim0))))
  obtainₛ A, law := ⟪t ∈ a | ∃ y, Rd_entry_d(t,y,f) ∧ Rd_entry_d(i,j,y)⟫ using I
  obtain ⟨d,dx,rule⟩ := left.exists_in digitCut qd ρ inside i ix (DigitCut (M:=M) a f i j)
    (by intro d; simp only [digitCut,schema_eval,digitCut_sat_l Z.1]; rfl) ⟨A,law⟩
  have sub : M.MemberSubset d a := fun t td => ((rule t).mp td).1
  have supported t (td : M.mem t d) : M.MemberSubset t U :=
    fun z zt => (r.union z).mpr ⟨t,sub t td,zt⟩
  have refl t (td : M.mem t d) : Sp_inter_d (M:=M) U t t :=
    fun z => ⟨fun zt => ⟨zt,supported t td z zt⟩,And.left⟩
  obtain ⟨t,ta,tt⟩ := r.chosen.trace r.union
  obtain ⟨s,st,sv⟩ := v
  obtain rfl := st.unique_l Z.1 tt
  obtain ⟨sel,un⟩ := p.selects left qm uv ux dx
    (fun z zd => ⟨supported z zd,r.chosen.2.1.2 z (sub z zd)⟩)
    tt ((rule _).mpr ⟨ta,x,sv,h⟩)
  refine ⟨d,sel,sub,⟨U,U,un,r.union,fun _ h => h,
    fun z zd => ⟨z,sub z zd,refl z zd⟩⟩,?_⟩
  intro z zd
  obtain ⟨_,y,zy,ij⟩ := (rule z).mp zd
  exact ⟨y,⟨z,refl z zd,zy⟩,ij⟩

include C in
theorem MapOn.decide (f : MapOn X Φ π) (test : digitQ ∈ Φ) (K : N.Models KP)
    {F : N.Domain → Prop} (r : Ft_rep_m J₀ F) (i j d : N.Domain) :
    Ct_real_dec_d J₀ r i j d ↔ Reads (M:=M) (π r.condition) (π r.support)
      (π r.graph) (π i) (π j) (π d) := by
  let ρ : Env N 6 := ⟨fun k => [r.condition,r.support,r.graph,i,j,d].get k,fun _ => i⟩
  have e := f.sat digitQ test ρ
  change Formula.satisfies ρ atomicRead_m ↔ Formula.satisfies (image_env_l π ρ) atomicRead_m at e
  rw [atomicRead_sat_l K.1,atomicRead_sat_l Z.1] at e
  exact e

#print axioms GroundRep.read_digit
#print axioms Prepared.write_digit
#print axioms MapOn.decide
end UltimateL.Intro.WeakCollapse.Steel66
