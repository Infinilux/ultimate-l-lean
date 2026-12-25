import UltimateL_Woodin44ODDecodedReal
import UltimateL_Woodin44ODNegativeQ

/-! Native (not external) injection into the actual quotient from the
decoded mutually generic perfect family. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem gh_cj_decoded_quotient_injection
    {R Q K V Y D q C : M.Domain} (eqv : Qt_equiv_d R Q) (quo : Qt_map_d R Q q C)
    (family : Fn0_d R V K)
    (actual : ∀ {x H t}, Rd_entry_d x H K → GhCjDecode (M:=M) Y D H t → M.mem t R)
    (apart : ∀ {x x' H H' t t'}, Rd_entry_d x H K → Rd_entry_d x' H' K →
      GhCjDecode (M:=M) Y D H t → GhCjDecode (M:=M) Y D H' t' →
      x≠x' → ¬Rd_entry_d t t' Q) :
    M.CardinalLessOrEqual J R C := by
  have ff := fn0_function_l (ZF.modelsKP Z) family
  have qf := fn0_function_l (ZF.modelsKP Z) quo.function
  obtainₛ (point) A,fa,ar := ⟪x ∈ R ↦ c ∈ C | ∃ H t, rd_entry0_sat_l(x,H,K) ∧
      GhCjDecode(Y,D,H,t) ∧ rd_entry0_sat_l(t,c,q)⟫ using J
  case value =>
    intro x xr
    obtain ⟨H,_,xh⟩ := family.2.1 x xr
    obtain ⟨t,tr⟩ := gh_cj_decode_exists Z Y D H
    obtain ⟨c,cc,tc⟩ := quo.function.2.1 t (actual xh tr)
    refine ⟨c,cc,⟨H,t,xh,tr,tc⟩,?_⟩
    rintro b ⟨U,t',xu,ur,tb⟩
    have eq : U=H := ff.1.2 _ _ _ xu xh
    subst U
    have eq' : t'=t := Z.1.eq_of_same_members t' t fun z => (ur z).trans (tr z).symm
    subst t'
    exact qf.1.2 _ _ _ tc tb
  refine ⟨A,fa,?_⟩
  intro x y c xc yc
  obtain ⟨_,H,t,xh,tr,tc⟩ := (ar x c).mp xc
  obtain ⟨_,U,s,yu,sr,sc⟩ := (ar y c).mp yc
  apply Classical.byContradiction
  intro ne
  exact apart xh yu tr sr ne ((quo.kernel_l Z.1 eqv tc sc).mp rfl)

include W Z
theorem gh_cj_fused_negative_injection
    {p v X I₀ S : N.Domain} {hi : Hb_d p I₀}
    (F : GhCjHodFrame W p v X I₀ hi) (loc : Baire_d I v X)
    (codes : GhCjCodePool W p X I₀)
    (edge : ∀ i j, Entry_d N i j S ↔ N.mem i I₀ ∧ N.mem j I₀ ∧ GhCjStronger W p i j)
    {R Q : M.Domain} (real : Baire_d J (e.map v) R) (eqv : Qt_equiv_d R Q)
    {φ : Formula 1 4} {ρ : Env (GhCjH W p) 4} (rd : GhCjFrameRead W e F R Q φ ρ)
    {u b : (GhCjH W p).Domain} (bp : KPair_d (GhCjH W p) b u u)
    (neg : Forces_d (GhCjH W p) F.J₂ F.S₂ F.J₂ (.neg φ) ρ b)
    (nm : ∀ t : Term 4, Name_d (GhCjH W p) F.J₂ (t.eval ρ))
    {V K q C : M.Domain} (pow : M.IsPowerSetOf V (e.map I₀)) (kf : Fn0_d R V K)
    (each : ∀ a H, Rd_entry_d a H K → M.mem (e.map u.val) H ∧
       Generic_d N I₀ S I₀ (fun j => M.mem (e.map j) H))
    (fusion : ∀ x y A B, Rd_entry_d x A K → Rd_entry_d y B K → x≠y →
       GhCjHits W p I₀ (fun i => M.mem (e.map i) A) (fun i => M.mem (e.map i) B))
    (quo : Qt_map_d R Q q C) :
    M.CardinalLessOrEqual J R C := by
  let Vg := GhCjH W p
  let Wg := ghCjWH W p
  let h := ghCjHodMap W p
  let f := h.composed e
  let P : Vg.Domain := ⟨I₀,hi⟩
  have sameP : F.carrier=P := Subtype.ext F.carrier_eq
  have pr : Prod_d Wg P F.S P F.S F.J₂ F.S₂ := by rw [← sameP]; exact F.prod
  have sub {x A} (ax : Rd_entry_d x A K) := (pow A).mp (kf.bound_l ax).2
  have decoded {x A t} (ax : Rd_entry_d x A K) (d : GhCjDecode (M:=M) (e.map F.Y.val) (e.map F.D.val) A t) :=
    gh_cj_decoded_real W Z e loc F.digits codes F.table edge real (sub ax) (each _ _ ax).2 d
  apply gh_cj_decoded_quotient_injection Z eqv quo kf (Y:=e.map F.Y.val) (D:=e.map F.D.val) decoded
  intro x y A B t s ax by' da db xy qt
  have ag := gh_cj_from_generic W (each _ _ ax).2 edge
  have bg := gh_cj_from_generic W (each _ _ by').2 edge
  let G := GhCjPairFilter (fun i : Vg.Domain => M.mem (f.map i) A) (fun i : Vg.Domain => M.mem (f.map i) B)
  have gm : Generic_d Vg F.J₂ F.S₂ F.J₂ G :=
    gh_cj_hod_pair_is_generic W hi ag bg (fusion x y A B ax by' xy) F.S F.J₂ F.S₂ F.edge pr F.order
  have base : G F.base := ⟨_,_,F.basePair,F.top_in W codes ag,F.top_in W codes bg⟩
  have gb : G b := ⟨u,u,bp,(each _ _ ax).1,(each _ _ by').1⟩
  obtain ⟨t',s',at',as',truth⟩ := rd A B (sub ax) (sub by') gm base
  have act {A' z} (sa : M.MemberSubset A' (e.map I₀))
      (d : GhCjDecode (M:=M) (e.map F.Y.val) (e.map F.D.val) A' z) :
      GhCjActivated f F.Y F.D (fun i => M.mem (f.map i) A') z :=
    (gh_cj_decode_equiv Wg Z f (P:=P) sa).mp d
  have te : t'=t := Z.1.eq_of_same_members t' t fun z => (at' z).trans ((act (sub ax) da z).symm)
  have se : s'=s := Z.1.eq_of_same_members s' s fun z => (as' z).trans ((act (sub by') db z).symm)
  subst t'
  subst s'
  obtain ⟨a,ga,pos⟩ := truth.mpr ⟨decoded ax da,decoded by' db,qt⟩
  obtain ⟨l,gl,lb,la⟩ := gm.directed _ _ gb ga
  have lq := gm.proper l gl
  exact (forces_neg_l Wg.1 φ ρ b).mp neg l ⟨lq.1,lq.2,lb⟩
    ((forces_regular_l F.order Wg φ ρ nm).1 a l (gm.proper a ga).1 ⟨lq.1,lq.2,la⟩ pos)

#print axioms gh_cj_fused_negative_injection
end UltimateL.Intro.RankMarker
