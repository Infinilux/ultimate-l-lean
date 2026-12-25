import UltimateL_Woodin44ODAxisNames
import UltimateL_Woodin44ODPairForcing

/-! One fixed two-name forcing query independent of the choice of filters,
and the canonical, literal digit sets interpreted in the original model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
set_option maxHeartbeats 900000
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhCjActivated (e : FullMap N M) (X D : N.Domain) (B : N.Domain → Prop) (t : M.Domain) : Prop :=
  ∀ u, M.mem u t ↔ ∃ d k, N.mem d X ∧ B k ∧ Rd_entry_d d k D ∧ e.map d=u

include W Z
/-- The product of two actual ambient filter sets is the ambient set
corresponding to their genuine product filter over the ground. -/
theorem gh_cj_product_filter_set {A B : M.Domain}
    (fa : ∀ x, M.mem x A → ∃ i, e.map i=x)
    (fb : ∀ x, M.mem x B → ∃ j, e.map j=x) :
    ∃ H, ∀ k, M.mem k H ↔ ∃ c, GhCjPairFilter (fun i => M.mem (e.map i) A)
      (fun i => M.mem (e.map i) B) c ∧ e.map c=k := by
  obtain ⟨H,prod⟩ := ZF.exists_cartesianProduct Z J A B
  refine ⟨H,fun k => (prod k).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,af,b,bh,kp⟩
    obtain ⟨i,rfl⟩ := fa a af
    obtain ⟨j,rfl⟩ := fb b bh
    obtain ⟨c,cp⟩ := I.total i j
    exact ⟨c,⟨i,j,cp,af,bh⟩,J.unique (image_kpair_l e.map e.full cp) kp⟩
  · rintro ⟨c,⟨i,j,cp,af,bh⟩,rfl⟩
    exact ⟨e.map i,af,e.map j,bh,image_kpair_l e.map e.full cp⟩

theorem gh_cj_named_pair_truth_with_names
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {P S J₂ S₂ b p w : N.Domain} (pr : Prod_d W P S P S J₂ S₂)
    (O : Cond_order_d N J₂ S₂ J₂) (hb : N.mem b J₂)
    {R Q : M.Domain} (real : Baire_d J (e.map w) R) {φ : Formula 1 2} (cl : φ.FreeClosed)
    (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ) (X D : N.Domain) :
    ∃ ρ : Env N 4, (∀ t : Term 4, Name_d N J₂ (t.eval ρ)) ∧ ∀ (A B : N.Domain → Prop),
      (∀ i, A i → N.mem i P) → (∀ i, B i → N.mem i P) →
      ∀ (_g : Generic_d N J₂ S₂ J₂ (GhCjPairFilter A B)), GhCjPairFilter A B b →
      ∀ H, (∀ y, M.mem y H ↔ ∃ a, GhCjPairFilter A B a ∧ e.map a=y) →
      ∃ a c, GhCjActivated e X D A a ∧ GhCjActivated e X D B c ∧
        ((∃ q, GhCjPairFilter A B q ∧ Forces_d N J₂ S₂ J₂
          (ghCjPairQuery_m (ghCjReadSchema φ cl) (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ q) ↔
          M.mem a R ∧ M.mem c R ∧ Rd_entry_d a c Q) := by
  obtain ⟨a,na,ar⟩ := gh_cj_left_name (M:=M) W pr hb X D
  obtain ⟨c,nc,cr⟩ := gh_cj_right_name (M:=M) W pr hb X D
  obtain ⟨P₀,ckp,np,_⟩ := zf_check_l N W hb p
  obtain ⟨W₀,ckw,nw,_⟩ := zf_check_l N W hb w
  let ρ : Env N 4 := ⟨fun i => [P₀,W₀,a,c].get i,fun _ => P₀⟩
  refine ⟨ρ,?_,?_⟩
  · intro t
    cases t with
    | free _ => exact np
    | bound i => exact Fin.cases np (Fin.cases nw (Fin.cases na (Fin.cases nc (fun i => i.elim0)))) i
  intro A B pa pb g gb H actual
  let G := GhCjPairFilter A B
  let E := extension_l N W J₂ S₂ J₂ G
  obtain ⟨u₀,hu⟩ := name_value_l (R:=S₂) (z:=J₂) (U:=G) np
  obtain ⟨u₁,hv⟩ := name_value_l (R:=S₂) (z:=J₂) (U:=G) nw
  obtain ⟨u₂,ha⟩ := name_value_l (R:=S₂) (z:=J₂) (U:=G) na
  obtain ⟨u₃,hc⟩ := name_value_l (R:=S₂) (z:=J₂) (U:=G) nc
  let η : Env E 4 := ⟨fun i => [u₀,u₁,u₂,u₃].get i,fun _ => u₀⟩
  have vals (i : Fin 4) : Qval_d N J₂ S₂ J₂ G (ρ.bound i) (η.bound i) := by
    exact Fin.cases hu (Fin.cases hv (Fin.cases ha (Fin.cases hc (fun x => x.elim0)))) i
  obtain ⟨j,old,read⟩ := gh_cj_forcing_original_Q W Z e ord O g actual real cl rep
  exact ⟨j.map u₂,j.map u₃,ar O g gb pa pb e j old _ ha,cr O g gb pa pb e j old _ hc,
    read ρ η vals ⟨b,P₀,gb,ckp,hu⟩ ⟨b,W₀,gb,ckw,hv⟩⟩

theorem gh_cj_named_pair_truth
    (ord : ∀ α, M.IsOrdinal α → ∃ v, e.map v=α)
    {P S J₂ S₂ b p w : N.Domain} (pr : Prod_d W P S P S J₂ S₂)
    (O : Cond_order_d N J₂ S₂ J₂) (hb : N.mem b J₂)
    {R Q : M.Domain} (real : Baire_d J (e.map w) R) {φ : Formula 1 2} (cl : φ.FreeClosed)
    (rep : GhCjRepresents Z (e.map w) R (e.map p) Q φ) (X D : N.Domain) :
    ∃ ρ : Env N 4, ∀ (A B : N.Domain → Prop),
      (∀ i, A i → N.mem i P) → (∀ i, B i → N.mem i P) →
      ∀ (_g : Generic_d N J₂ S₂ J₂ (GhCjPairFilter A B)), GhCjPairFilter A B b →
      ∀ H, (∀ y, M.mem y H ↔ ∃ a, GhCjPairFilter A B a ∧ e.map a=y) →
      ∃ a c, GhCjActivated e X D A a ∧ GhCjActivated e X D B c ∧
        ((∃ q, GhCjPairFilter A B q ∧ Forces_d N J₂ S₂ J₂
          (ghCjPairQuery_m (ghCjReadSchema φ cl) (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ q) ↔
          M.mem a R ∧ M.mem c R ∧ Rd_entry_d a c Q) := by
  obtain ⟨ρ,_,rd⟩ := gh_cj_named_pair_truth_with_names W Z e ord pr O hb real cl rep X D
  exact ⟨ρ,rd⟩

#print axioms gh_cj_product_filter_set
#print axioms gh_cj_named_pair_truth
end UltimateL.Intro.RankMarker

