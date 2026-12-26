import UBPointedZFEnvelope
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2000000

include Z in
theorem vp_subset_cond_order {P L : M.Domain}
    (law : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q) :
    Cond_order_d M P L P :=
  ⟨fun p pp=>(law p p).mpr ⟨pp,pp,fun _ h=>h⟩,
    fun p q r pp _qq rr pq qr=>(law p r).mpr ⟨pp,rr,
      fun x xp=>((law q r).mp qr).2.2 x (((law p q).mp pq).2.2 x xp)⟩,
    fun p _pp pq=>(KP.mem_irrefl_d K P ((law p P).mp pq).2.1).elim⟩

include W in
/-- Construct the pointed-tree poset inside the actual same-real
all-ordinal inner model, and identify its complete condition set
and its order with the original outer pointed forcing. -/
theorem vp_inner_pointed_poset (e : FullMap N M)
    {w R F U : N.Domain} {S Q L : M.Domain}
    (real : Baire_d J (e.map w) (e.map R))
    (space : Fseq_space_d J (e.map w) (e.map w) (e.map F))
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a)
    (same : ∀ x y,M.mem x (e.map R) → M.mem y (e.map R) →
      (RelLe S x y ↔ RelLe (e.map U) x y))
    (qlaw : ∀ T,M.mem T Q ↔ VpTreeOnly (M:=M) (e.map R) S (e.map F) T)
    (qo : ∀ a b,Rd_entry_d a b L ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b) :
    ∃ Q0 L0 : N.Domain,e.map Q0=Q ∧
      (∀ T,N.mem T Q0 ↔ VpTreeOnly (M:=N) R U F T) ∧
      (∀ a b,Rd_entry_d a b L0 ↔ N.mem a Q0 ∧ N.mem b Q0 ∧ N.MemberSubset a b) ∧
      Cond_order_d N Q0 L0 Q0 ∧
      ∀ a b,Rd_entry_d a b L0 ↔ Rd_entry_d (e.map a) (e.map b) L := by
  obtainₛ Q0,q0r := ⟪T ∈ 𝒫(F) | VpTreeOnly(R,U,F,T)⟫ using I
  have q0law T : N.mem T Q0 ↔ VpTreeOnly (M:=N) R U F T :=
    (q0r T).trans ⟨And.right,fun h=>⟨h.1.1.1,h⟩⟩
  obtainₛ L0,_rel,l0 := ⟪a,b ∈ Q0 | a ⊆ b⟫ using I
  have eq := vp_pointed_poset_capture Z W e real space ords q0law
    (fun T=>(qlaw T).trans (vp_tree_only_degree_invariant Z real space same))
  refine ⟨Q0,L0,eq,q0law,l0,vp_subset_cond_order W l0,?_⟩
  intro a b
  exact (l0 a b).trans ((and_congr (show N.mem a Q0 ↔ M.mem (e.map a) Q from eq ▸ e.mem.symm)
    (and_congr (show N.mem b Q0 ↔ M.mem (e.map b) Q from eq ▸ e.mem.symm)
      (image_subset_iff_l e.map e.inj e.full).symm)).trans (qo _ _).symm)

include Z W in
/-- Restriction of a genuine outer generic to a full image of
exactly the same forcing. All local dense tests become true outer
dense tests since the whole condition set is captured. -/
theorem vp_generic_reflect (e : FullMap N M) {P0 L0 : N.Domain} {P L : M.Domain} {G : M.Domain → Prop}
    (eq : e.map P0=P)
    (order : ∀ a b,N.mem a P0 → N.mem b P0 →
      (Rd_entry_d a b L0 ↔ Rd_entry_d (e.map a) (e.map b) L))
    (gen : Generic_d M P L P G) :
    Generic_d N P0 L0 P0 (fun q=>G (e.map q)) := by
  have mem p : N.mem p P0 ↔ M.mem (e.map p) P := eq ▸ e.mem.symm
  have proper p (pg : G (e.map p)) : N.mem p P0 := (mem p).mpr (gen.proper _ pg).1
  have nz p (pp : N.mem p P0) : p≠P0 := fun h=>KP.mem_irrefl_d K0 P0 (h ▸ pp)
  refine ⟨fun p pg=>⟨proper p pg,nz p (proper p pg)⟩,?_,?_,?_,?_⟩
  · obtain ⟨p,pg⟩ := gen.inhabited
    obtain ⟨p0,p0P,ep⟩ := (e.full P0 p).mp (eq.symm ▸ (gen.proper p pg).1)
    exact ⟨p0,ep.symm ▸ pg⟩
  · intro p q pg qq pq
    exact gen.upward _ _ pg ((mem q).mp qq) ((order p q (proper p pg) qq).mp pq)
  · intro p q pg qg
    obtain ⟨r,rg,rp,rq⟩ := gen.directed _ _ pg qg
    obtain ⟨r0,r0P,er⟩ := (e.full P0 r).mp (eq.symm ▸ (gen.proper r rg).1)
    subst r
    exact ⟨r0,rg,(order r0 p r0P (proper p pg)).mpr rp,(order r0 q r0P (proper q qg)).mpr rq⟩
  · intro p pg D dense
    have big : Dense_d M P L P (fun r=>M.mem r (e.map D)) (e.map p) := by
      intro q qp
      obtain ⟨q0,q0P,eq0⟩ := (e.full P0 q).mp (eq.symm ▸ qp.1)
      subst q
      obtain ⟨r,rq,rd⟩ := dense q0 ⟨q0P,nz q0 q0P,(order q0 p q0P (proper p pg)).mpr qp.2.2⟩
      have rP := (mem r).mp rq.1
      exact ⟨e.map r,⟨rP,fun h=>KP.mem_irrefl_d K P (h ▸ rP),
        (order r q0 rq.1 q0P).mp rq.2.2⟩,e.mem.mpr rd⟩
    obtain ⟨q,qg,qd⟩ := gen.meets (e.map p) pg (e.map D) big
    obtain ⟨q0,q0D,eq0⟩ := (e.full D q).mp qd
    exact ⟨q0,eq0.symm ▸ qg,q0D⟩

/-- Products of the two literally identical posets are themselves
the same native product condition set, with exact order pullback. -/
theorem vp_product_poset_image (e : FullMap N M)
    {Q0 L0 C0 V0 : N.Domain} {Q L C V : M.Domain}
    (eq : e.map Q0=Q)
    (ord : ∀ a b,N.mem a Q0 → N.mem b Q0 →
      (Rd_entry_d a b L0 ↔ Rd_entry_d (e.map a) (e.map b) L))
    (small : Prod_d W Q0 L0 Q0 L0 C0 V0)
    (big : Prod_d Z Q L Q L C V) :
    e.map C0=C ∧ ∀ a b,N.mem a C0 → N.mem b C0 →
      (Rd_entry_d a b V0 ↔ Rd_entry_d (e.map a) (e.map b) V) := by
  have mem p : N.mem p Q0 ↔ M.mem (e.map p) Q := eq ▸ e.mem.symm
  have ceq : e.map C0=C := by
    apply Z.1.eq_of_same_members
    intro c
    constructor
    · intro cc
      obtain ⟨c0,c0c,rfl⟩ := (e.full C0 c).mp cc
      obtain ⟨a,aq,b,bq,ab⟩ := (small.pair c0).mp c0c
      exact (big.pair _).mpr ⟨e.map a,(mem a).mp aq,e.map b,(mem b).mp bq,image_kpair_l e.map e.full ab⟩
    · intro cc
      obtain ⟨a,aq,b,bq,ab⟩ := (big.pair c).mp cc
      obtain ⟨a0,a0q,ea⟩ := (e.full Q0 a).mp (eq.symm ▸ aq)
      obtain ⟨b0,b0q,eb⟩ := (e.full Q0 b).mp (eq.symm ▸ bq)
      subst a
      subst b
      obtain ⟨c0,c0p⟩ := I.total a0 b0
      have ec := kpair_unique_l M Z.1 (image_kpair_l e.map e.full c0p) ab
      exact ec ▸ e.mem.mpr ((small.pair c0).mpr ⟨a0,a0q,b0,b0q,c0p⟩)
  refine ⟨ceq,?_⟩
  intro c d cc dc
  obtain ⟨a,aq,b,bq,ab⟩ := (small.pair c).mp cc
  obtain ⟨u,uq,v,vq,uv⟩ := (small.pair d).mp dc
  exact (Prod_d.pair_order_l W small cc dc ab uv).trans
    ((and_congr (ord a u aq uq) (ord b v bq vq)).trans
      (Prod_d.pair_order_l Z big (ceq ▸ e.mem.mpr cc) (ceq ▸ e.mem.mpr dc)
        (image_kpair_l e.map e.full ab) (image_kpair_l e.map e.full uv)).symm)

#print axioms vp_inner_pointed_poset
#print axioms vp_generic_reflect
#print axioms vp_product_poset_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
