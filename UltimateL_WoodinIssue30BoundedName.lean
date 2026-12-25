import UltimateL_WoodinIssue30SingleStage
/-!
# Steel 6.5: actual bounded check-subset names in the small source

Use the library construction of a real name in the ambient ZFC model,
then reflect its exact finite specification into the KP collapse.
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
set_predicate Accept / accept_m (a τ i j c) in M using ext :=
  ⟪∃ d t v, kpair_sat_l(d,i,j) ∧ Check_d(a,d,t) ∧ kpair_sat_l(v,t,c) ∧ v ∈ τ⟫

set_predicate AcceptTest / acceptTest_m (v:5) bound in M using ext :=
  ⟪Accept(v[0] ,v[1] ,v[2] ,v[3] ,v[4] )⟫
end

section
variable (J : M.Models KP)
local_alias "I₁" => kp_pair_l J

set_predicate NameExists / nameExists_m (v:5) bound in M using I₁,J.1 :=
  ⟪∃ D τ, Formula.satisfies_isCartesianProduct_iff(D,v[0] ,v[0] ) ∧
    Ck_bound_d(v[1] ,v[2] ,D,τ) ∧ Name_d(v[1] ,τ) ∧
      ∀ i ∈ v[0] , ∀ j ∈ v[0] , ∀ c ∈ v[1] ,
        (Accept(v[2] ,τ,i,j,c) ↔ Reads(v[2] ,v[3] ,v[4] ,i,j,c))⟫
end

noncomputable def acceptQ : Lr_formula := ⟨5,acceptTest_m,acceptTest_m_freeClosed⟩
noncomputable def nameQ : Lr_formula := ⟨5,nameExists_m,nameExists_m_freeClosed⟩

include C in
theorem MapOn.accept (f : MapOn X Φ π) (q : acceptQ ∈ Φ) (K : N.Models KP)
    (a τ i j c : N.Domain) :
    Accept (M:=N) a τ i j c ↔ Accept (M:=M) (π a) (π τ) (π i) (π j) (π c) := by
  let ρ : Env N 5 := ⟨fun u => [a,τ,i,j,c].get u,fun _ => i⟩
  have h := f.sat acceptQ q ρ
  change Formula.satisfies ρ acceptTest_m ↔ Formula.satisfies (image_env_l π ρ) acceptTest_m at h
  rw [acceptTest_sat_l K.1,acceptTest_sat_l Z.1] at h
  exact h

theorem GroundRep.name (r : GroundRep C w V X U a f) (aq : M.mem a A) :
    ∃ D τ, M.IsCartesianProduct I D w w ∧ Ck_bound_d (M:=M) A a D τ ∧ Name_d M A τ ∧
      ∀ i, M.mem i w → ∀ j, M.mem j w → ∀ c, M.mem c A →
        (Accept (M:=M) a τ i j c ↔ Reads (M:=M) a U f i j c) := by
  let s : Ft_rep_m I (Selected C w V X) := ⟨a,U,r.union,f,r.fn,r.domain,r.chosen⟩
  obtainₛ D, prod := ⟪w × w⟫ using I
  obtain ⟨τ,bd,rule⟩ := ct_real_name_l Z s aq prod
  refine ⟨D,τ,prod,bd,bd.name_l Z aq,?_⟩
  intro i iw j jw c cq
  constructor
  · rintro ⟨d,t,v,ij,dt,tc,vt⟩
    obtain ⟨i',j',d',t',c',_,_,ij',dt',_,tc',dec⟩ := (rule v).mp vt
    obtain ⟨rfl,rfl⟩ := I.injective tc tc'
    obtain rfl := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair k) a d d' t dt dt'
    obtain ⟨rfl,rfl⟩ := I.injective ij ij'
    exact dec
  · intro dec
    obtain ⟨d,ij⟩ := I.total i j
    obtain ⟨t,dt,_⟩ := zf_check_l M Z aq d
    obtain ⟨v,tc⟩ := I.total t c
    exact ⟨d,t,v,ij,dt,tc,(rule v).mpr ⟨i,j,d,t,c,iw,jw,ij,dt,cq,tc,dec⟩⟩

theorem MapOn.name (left : MapOn X Φ π) (q : OnStages Φ) (name : nameQ ∈ Φ)
    (r : Rep C w V X π K) (n Q : N.Domain) (nw : π n = w) (rq : N.mem r.condition Q) :
    ∃ D τ, N.IsCartesianProduct J₀ D n n ∧ Ck_bound_d (M:=N) Q r.condition D τ ∧
      Name_d N Q τ ∧ ∀ i, N.mem i n → ∀ j, N.mem j n → ∀ c, N.mem c Q →
        (Accept (M:=N) r.condition τ i j c ↔ Ct_real_dec_d J₀ r i j c) := by
  subst w
  let ρ : Env N 5 := ⟨fun i => [n,Q,r.condition,r.support,r.graph].get i,fun _ => n⟩
  have h := left.sat nameQ name ρ
  change Formula.satisfies ρ nameExists_m ↔ Formula.satisfies (image_env_l π ρ) nameExists_m at h
  rw [nameExists_sat_l K,nameExists_sat_l k] at h
  exact h.mpr ((q.atoms.lift left r).name ((left.mem _ _).mp rq))

#print axioms GroundRep.name
#print axioms MapOn.name
#print axioms MapOn.accept
end UltimateL.Intro.WeakCollapse.Steel66
