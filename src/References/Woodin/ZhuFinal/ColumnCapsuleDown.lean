import ColumnMartin
import SmallProjectionName
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem specified_column_tree {w R η γ q₀ inj₀ f g d e E P B : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (ord : M.IsOrdinal η) (pair₀ : M.IsCartesianProduct I q₀ w η)
    (inj₀ok : M.IsSetInjectionFromTo I inj₀ q₀ γ) (dr : M.mem d R) (er : M.mem e R)
    (orig : GhOrdinaryProjection Z w η B)
    (edge : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B))
    (column : ∀ x, M.mem x R →
      (M.mem x E ↔ GhPackedPositiveColumn (M:=M) w R f g d P e x)) :
    GhOrdinaryProjection Z w γ E := by
  obtain ⟨Q,F,T,pQ,fs,_,read⟩ := orig
  obtainₛ A,prod := ⟪w × Q⟫ using I
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z real.1 A
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨S,tree,words⟩ := column_tree (z:=z) (f:=f) (g:=g) (d:=d) (e:=e)
    (Q:=Q) (T:=T) (w:=w) (G:=G) Z
  have exactS x (xf : Fn0_d w w x) : Tp_projection_d I w w A G S x ↔ M.mem x E :=
    Iff.trans ⟨column_sound Z real idx zw dr er pQ prod fs gs words read edge,
      column_complete Z real idx ze ord xf (fn0_of_function_l K ((real.2 d).mp dr)) er
        pQ prod fs words read edge⟩ (column x ((real.2 x).mpr (fn0_function_l K xf))).symm
  obtain rfl : Q = q₀ := Z.1.eq_of_same_members _ _ fun a => (pQ a).trans (pair₀ a).symm
  obtainₛ A',prod' := ⟪w × γ⟫ using I
  obtain ⟨G',gs'⟩ := ZF.fseq_space_exists_l I Z real.1 A'
  obtain ⟨_,rec'⟩ := exists_coord_inj Z prod prod' inj₀ok
  obtain ⟨T',tree',_,pres⟩ := recode_tree_of_inj Z real.1 rec' gs gs' tree
  exact ⟨A',G',T',prod',gs',tree',fun x xf => (pres x).trans (exactS x xf)⟩



def PositiveCarrierAt (w R f g H α : M.Domain) : Prop :=
  ∃ T P F B, M.mem H T ∧ Wc_map_d R P T F ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
    M.MemberSubset B R ∧ GhOrdinaryProjection Z w α B ∧
    ∀ a b, M.mem a R → M.mem b R → (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)

theorem marked_at_alphabet {w R α γ q₀ inj₀ x f g H : M.Domain}
    (real : Baire_d I w R) (choice : Rcc_d I w R)
    (idx : Kc_index_d I w f g) (ord : M.IsOrdinal α)
    (pair₀ : M.IsCartesianProduct I q₀ w α) (inj₀ok : M.IsSetInjectionFromTo I inj₀ q₀ γ)
    (marked : GhMarkedCapsule (M:=M) H R x f g)
    (carrier : PositiveCarrierAt Z w R f g H α) :
    ∃ E N, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀ y, M.mem y N ↔ M.mem y R ∧ ¬ M.mem y E) ∧
      GhOrdinaryProjection Z w γ E ∧ GhOrdinaryProjection Z w γ N := by
  obtain ⟨E,eh,N,nh,er,nr,neq,pass⟩ := marked
  obtain ⟨T,P,F,B,ht,wf,ed,_,proj,read⟩ := carrier
  have comp : ∀ y, M.mem y N ↔ M.mem y R ∧ ¬ M.mem y E :=
    fun y => ⟨fun yn => ⟨nr y yn,(neq y (nr y yn)).mp yn⟩,fun ⟨yr,no⟩ => (neq y yr).mpr no⟩
  obtain ⟨D,e,ne,digits,ere,nre,both⟩ := gh_positive_digit_dual Z real choice idx wf ed
    (wf.transitive H ht E eh) (wf.transitive H ht N nh) er comp
  obtain ⟨d,dr,pack⟩ := gh_encode_packed_chart Z real idx (fn0_function_l K digits)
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

  exact ⟨E,N,er,pass,comp,specified_column_tree Z real idx ord pair₀ inj₀ok dr ere proj read
    (fun y yr => ((both y yr).1).trans (pcol e y)),
    specified_column_tree Z real idx ord pair₀ inj₀ok dr nre proj read
    (fun y yr => (neq y yr).trans (((both y yr).2).trans (pcol ne y)))⟩

variable {N : Structure.{0}} (W : N.Models ZF) (j : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
theorem small_positive_carrier_descends {w R θ α x f g : N.Domain} {H : M.Domain}
    (real : Baire_d J w R) (same : Baire_d I (j.map w) (j.map R))
    (ad : AD_d I) (dc : Dc_d I (j.map w))
    (idx : Kc_index_d I (j.map w) (j.map f) (j.map g))
    (th : Theta J R θ) (bounded : N.mem α θ)
    (marked : GhMarkedCapsule (M:=M) H (j.map R) (j.map x) (j.map f) (j.map g))
    (car : PositiveCarrierAt Z (j.map w) (j.map R) (j.map f) (j.map g) H (j.map α)) :
    ∃ E, GhFixedGoal (M:=N) x f g E R ∧ GhTwoSuslin W w R E := by
  obtain ⟨q,pq⟩ := ZF.exists_cartesianProduct W J w α
  obtain ⟨γ,i,gt,_,inj⟩ := gh_packed_letters W pq real th bounded
  have pq' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full pq
  have inj' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) j.map j.inj j.full inj
  have oa := (image_ordinal_kp_iff_l j.map j.inj j.full (ZF.modelsKP W) K).mp (th.1.mem bounded)
  have choice := gh_choice_of_dc Z same.1 ⟨j.map f,(same.2 _).mpr (fn0_function_l K idx.fst)⟩ dc
  obtain ⟨E,C,er,pass,comp,et,ct⟩ := marked_at_alphabet Z same choice idx oa pq' inj' marked car
  obtain ⟨e,es,rfl,et'⟩ := name_of_small_projected_set Z W j real same ad th gt er et
  obtain ⟨c,_,rfl,ct'⟩ := name_of_small_projected_set Z W j real same ad th gt
      (fun z zc=>(comp z).mp zc |>.1) ct
  have cr : ∀ z, N.mem z c ↔ N.mem z R ∧ ¬ N.mem z e := fun z =>
    j.mem.symm.trans ((comp (j.map z)).trans (and_congr j.mem (not_congr j.mem)))
  refine ⟨e,(fixed_truth_shared Z W j ..).mpr pass,es,c,γ,γ,cr,th.1.mem gt,et',th.1.mem gt,ct'⟩

#print axioms small_positive_carrier_descends
end UltimateL.RouteCol
