import ColumnComplete
import UltimateL_WoodinGHSCSCarrierSeparation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Intro UltimateL.Maximality UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem column_small_projection {w R η θ f g d e E P B : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (th : Theta I R θ) (low : M.mem η θ) (dr : M.mem d R) (er : M.mem e R)
    (orig : GhOrdinaryProjection Z w η B)
    (edge : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B))
    (column : ∀ x, M.mem x R →
      (M.mem x E ↔ GhPackedPositiveColumn (M:=M) w R f g d P e x)) :
    ∃ γ, M.mem γ θ ∧ GhOrdinaryProjection Z w γ E := by
  obtain ⟨Q,F,T,pQ,fs,_,read⟩ := orig
  obtainₛ A,prod := ⟪w × Q⟫ using I
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z real.1 A
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨S,tree,words⟩ := column_tree (z:=z) (f:=f) (g:=g) (d:=d) (e:=e)
    (Q:=Q) (T:=T) (w:=w) (G:=G) Z
  have exactS x (xf : Fn0_d w w x) : Tp_projection_d I w w A G S x ↔ M.mem x E :=
    Iff.trans ⟨column_sound Z real idx zw dr er pQ prod fs gs words read edge,
      column_complete Z real idx ze (th.1.mem low) xf (fn0_of_function_l K ((real.2 d).mp dr)) er
        pQ prod fs words read edge⟩ (column x ((real.2 x).mpr (fn0_function_l K xf))).symm
  obtain ⟨γ,u,gt,_,inj⟩ := gh_packed_letters Z pQ real th low
  obtainₛ A',prod' := ⟪w × γ⟫ using I
  obtain ⟨G',gs'⟩ := ZF.fseq_space_exists_l I Z real.1 A'
  obtain ⟨_,rec'⟩ := exists_coord_inj Z prod prod' inj
  obtain ⟨T',tree',_,pres⟩ := recode_tree_of_inj Z real.1 rec' gs gs' tree
  exact ⟨γ,gt,A',G',T',prod',gs',tree',fun x xf => (pres x).trans (exactS x xf)⟩

theorem exact_fixed_scs_from_positive_capsule {w R θ x f g H : M.Domain}
    (real : Baire_d I w R) (choice : Rcc_d I w R)
    (idx : Kc_index_d I w f g) (th : Theta I R θ)
    (marked : GhMarkedCapsule (M:=M) H R x f g)
    (carrier : GhPositiveCarrier Z w R f g H) :
    ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhTwoSuslin Z w R E := by
  obtain ⟨E,eh,N,nh,er,nr,neq,pass⟩ := marked
  obtain ⟨T,P,F,α,B,ht,wf,ed,oa,_,proj,read⟩ := carrier
  have comp : ∀ y, M.mem y N ↔ M.mem y R ∧ ¬ M.mem y E :=
    fun y => ⟨fun yn => ⟨nr y yn,(neq y (nr y yn)).mp yn⟩,fun ⟨yr,no⟩ => (neq y yr).mpr no⟩
  obtain ⟨D,e,ne,digits,ere,nre,both⟩ := gh_positive_digit_dual Z real choice idx wf ed
    (wf.transitive H ht E eh) (wf.transitive H ht N nh) er comp
  obtain ⟨d,dr,pack⟩ := gh_encode_packed_chart Z real idx (fn0_function_l K digits)
  obtain ⟨β,bt,tree⟩ := gh_small_suslin_projection Z real th oa proj
  have pcol (a y : M.Domain) :
      (∃ c, M.mem c R ∧ Rd_entry_d c a P ∧ GhPositiveDigits (M:=M) w f g D P y c) ↔
        GhPackedPositiveColumn (M:=M) w R f g d P a y := by
    apply exists_congr; intro c
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · intro h n nw i k ni nk ik
      obtain ⟨b,_,nb⟩ := digits.2.1 n nw
      exact ⟨b,((pack n b).mp nb).2,h n nw i k b ni nk ik nb⟩
    · intro h n nw i k b ni nk ik nb
      obtain ⟨v,rv,vc⟩ := h n nw i k ni nk ik
      obtain rfl := (fn0_function_l K digits).1.2 n b v nb ((pack n v).mpr ⟨nw,rv⟩)
      exact vc
  obtain ⟨γ,gt,etree⟩ := column_small_projection Z real idx th bt dr ere tree read
    (fun y yr => ((both y yr).1).trans (pcol e y))
  obtain ⟨ν,nt,ntree⟩ := column_small_projection Z real idx th bt dr nre tree read
    (fun y yr => (neq y yr).trans (((both y yr).2).trans (pcol ne y)))
  exact ⟨E,pass,er,N,γ,ν,comp,th.1.mem gt,etree,th.1.mem nt,ntree⟩
#print axioms column_small_projection
#print axioms exact_fixed_scs_from_positive_capsule
end UltimateL.RouteCol
