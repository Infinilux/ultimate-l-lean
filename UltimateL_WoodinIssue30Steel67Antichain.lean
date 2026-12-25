import UltimateL_WoodinIssue30Steel67
/-!
# Steel 6.7 in the repository's actual maximal-antichain language
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}

open YesMetaZFC.Model.Forcing.Internal

variable {C} {D b Q : M.Domain}

theorem max_predense (car : Ct_carrier_d I w W Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (maximal : Max_antichain_d M Q R Q D) : Ct_predense_d I w W D := by
  intro a ha
  have aq := (car a).mpr ha
  obtain ⟨b,bd,c,hc,cb⟩ := maximal.2 a aq (fun h => KP.mem_irrefl_d k Q (h ▸ aq))
  have cq := ((order c b).mp cb).1
  exact ⟨b,bd,(car b).mp (maximal.1.1 b bd).1,c,(car c).mp cq,
    ((order c a).mp hc.2.2).2.2,((order c b).mp cb).2.2⟩

theorem Point.meet (point : Point C w Λ b P X)
    (hu : M.IsUnionOf U b) (dl : M.mem δ Λ) (dx : M.mem δ X)
    (succ : SuccessorWoodin C δ) (rank : V_d I δ W) (low : M.mem U W)
    (car : Ct_carrier_d I w W Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (dx' : M.mem D X) (maximal : Max_antichain_d M Q R Q D) :
    ∃ a, M.mem a D ∧ M.mem a X ∧ Ct_cond_d I w W a ∧
      ∃ B t, M.IsUnionOf B a ∧ Sp_inter_d B X t ∧ M.mem t a := by
  obtain ⟨_,_,_,U',hu',_,catchAll⟩ := point
  obtain rfl := Z.1.eq_of_same_members U' U (fun z => (hu' z).trans (hu z).symm)
  have conditions a (ad : M.mem a D) := (car a).mp (maximal.1.1 a ad).1
  obtain ⟨a,ad,ax,t,ta,hit⟩ := catchAll δ dl dx succ W rank low D dx'
    (fun a ad => (conditions a ad).1.1) (max_predense (C:=C) car order maximal)
  have ca := conditions a ad
  obtain ⟨_,B,_,union,_⟩ := ca.1
  refine ⟨a,ad,ax,ca,B,t,union,?_,ta⟩
  intro z
  refine ⟨fun h => ⟨hit.1 z h,(union z).mpr (hit.2.1 z h)⟩,?_⟩
  rintro ⟨zx,zb⟩
  obtain ⟨u,ua,zu⟩ := (union z).mp zb
  exact hit.2.2 u ua z zu zx

theorem actual_steel_6_7 (C : M.Models ZFC) (hw : M.IsOmega w) (rank : V_d I Λ V)
    (cond : Ct_cond_d I w V b) :
    ∃ S A, Cs_stationary_d I w V S A ∧ ∀ X, M.mem X A →
      Bh_elem_d I w V X ∧ M.mem b X ∧
      ∃ U t, M.IsUnionOf U b ∧ Sp_inter_d U X t ∧ M.mem t b ∧
      ∀ δ, M.mem δ Λ → M.mem δ X → SuccessorWoodin C δ →
        ∃ W Q R, V_d I δ W ∧ Ct_carrier_d I w W Q ∧
          (∀ a c, Entry_d M a c R ↔ M.mem a Q ∧ M.mem c Q ∧ Ft_le_d a c) ∧
          Cond_order_d M Q R Q ∧
          (M.mem U W → ∀ D, M.mem D X → Max_antichain_d M Q R Q D →
            ∃ a, M.mem a D ∧ M.mem a X ∧ Ct_cond_d I w W a ∧
              ∃ B t, M.IsUnionOf B a ∧ Sp_inter_d B X t ∧ M.mem t a) := by
  obtain ⟨S,A,stat,points⟩ := steel_6_7 C hw rank cond
  refine ⟨S,A,stat,?_⟩
  intro X xa
  have point := (points X).mp xa
  obtain ⟨el,_,bx,U,hu,⟨t,tb,hit⟩,_⟩ := point
  refine ⟨el,bx,U,t,hu,hit,tb,?_⟩
  intro δ dl dx succ
  obtain ⟨_,W,_,_,reg,_,ew,_⟩ := succ.1
  obtain ⟨Q,R,car,order,po,_⟩ := ct_rank_exists_l C hw reg.isLimitOrdinal ew
  exact ⟨W,Q,R,ew,car,order,po,fun low _ hD h =>
    Point.meet ((points X).mp xa) hu dl dx succ ew low car order hD h⟩

#print axioms Point.meet
#print axioms actual_steel_6_7
end UltimateL.Intro.WeakCollapse.Steel67
