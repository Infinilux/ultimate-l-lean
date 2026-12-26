import ColumnDegreeCapture
import YesMetaZFC.Model.Forcing.Order.ProductRight
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GroundDiscord / groundDiscord_m (X P Q Y N V W c) in M using Z.1 :=
  ⟪∃ a ∈ X, ∃ p ∈ P, ∃ q ∈ Q, kpair0_sat_l(c,p,q) ∧
    ((rd_entry0_sat_l(a,p,Y) ∧ rd_entry0_sat_l(a,q,W)) ∨
     (rd_entry0_sat_l(a,p,N) ∧ rd_entry0_sat_l(a,q,V)))⟫

set_predicate GroundSettled / groundSettled_m (X P Q Y N V W C L c) in M using Z.1 :=
  ⟪GroundDiscord(X,P,Q,Y,N,V,W,c) ∨
    (∀ d ∈ C, rd_entry0_sat_l(d,c,L) → ¬ GroundDiscord(X,P,Q,Y,N,V,W,d))⟫

include Z in
theorem generic_decision_below {P R X Y N : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P R P) (gen : Generic_d M P R P G)
    (dense : ∀ a, M.mem a X → ∀ p, M.mem p P → ∃ q, M.mem q P ∧ Rd_entry_d q p R ∧
      (Rd_entry_d a q Y ∨ Rd_entry_d a q N))
    {p a : M.Domain} (gp : G p) (ax : M.mem a X) :
    ∃ q,G q ∧ Rd_entry_d q p R ∧ (Rd_entry_d a q Y ∨ Rd_entry_d a q N) := by
  obtainₛ D,read := ⟪q ∈ P | rd_entry0_sat_l(q,p,R) ∧
    (rd_entry0_sat_l(a,q,Y) ∨ rd_entry0_sat_l(a,q,N))⟫ using I
  have dd : Dense_d M P R P (fun q=>M.mem q D) p := by
    intro r rp
    obtain ⟨q,qp,qr,dec⟩ := dense a ax r rp.1
    have ne : q≠P := fun eq=>KP.mem_irrefl_d K P (eq ▸ qp)
    exact ⟨q,⟨qp,ne,qr⟩,(read q).mpr ⟨qp,ord.trans q r p qp rp.1 (gen.proper p gp).1 qr rp.2.2,dec⟩⟩
  obtain ⟨q,gq,qd⟩ := gen.meets p gp D dd
  exact ⟨q,gq,((read q).mp qd).2⟩

/-- Actual product-generic subset-intersection argument: two decision tables in
the ground with two mutually generic filters realizing the same bits cannot add
a new subset of a ground set. No homogeneity assumption. -/
theorem product_decision_intersection {P R Q S C L X Y N V W : M.Domain}
    {G H : M.Domain → Prop} {A : M.Domain → Prop}
    (po : Cond_order_d M P R P) (qo : Cond_order_d M Q S Q)
    (prod : Prod_d Z P R Q S C L)
    (gg : Generic_d M P R P G) (hh : Generic_d M Q S Q H)
    (pairgen : Generic_d M C L C (fun c=>∃ p q,G p ∧ H q ∧ KPair_d M c p q))
    (left : ∀ a, M.mem a X → ∀ p, M.mem p P → ∃ q, M.mem q P ∧ Rd_entry_d q p R ∧
      (Rd_entry_d a q Y ∨ Rd_entry_d a q N))
    (right : ∀ a, M.mem a X → ∀ p, M.mem p Q → ∃ q, M.mem q Q ∧ Rd_entry_d q p S ∧
      (Rd_entry_d a q V ∨ Rd_entry_d a q W))
    (yt : ∀ a p,M.mem a X → G p → Rd_entry_d a p Y → A a)
    (nt : ∀ a p,M.mem a X → G p → Rd_entry_d a p N → ¬ A a)
    (vt : ∀ a p,M.mem a X → H p → Rd_entry_d a p V → A a)
    (wt : ∀ a p,M.mem a X → H p → Rd_entry_d a p W → ¬ A a) :
    ∃ B, ∀ a,M.mem a B ↔ M.mem a X ∧ A a := by
  obtainₛ D,dr := ⟪c ∈ C | GroundSettled(X,P,Q,Y,N,V,W,C,L,c)⟫ using I
  obtain ⟨p₀,gp⟩ := gg.inhabited
  obtain ⟨q₀,hq⟩ := hh.inhabited
  obtain ⟨c₀,pair₀⟩ := I.total p₀ q₀
  have cg := show ∃ p q,G p ∧ H q ∧ KPair_d M c₀ p q from ⟨p₀,q₀,gp,hq,pair₀⟩
  have co : Dense_d M C L C (fun c=>M.mem c D) c₀ := by
    intro r rr
    by_cases bad : ∃ s,M.mem s C ∧ Rd_entry_d s r L ∧ GroundDiscord X P Q Y N V W s
    · obtain ⟨s,sc,sr,dis⟩ := bad
      exact ⟨s,⟨sc,fun eq=>KP.mem_irrefl_d K C (eq ▸ sc),sr⟩,(dr s).mpr ⟨sc,.inl dis⟩⟩
    · obtain ⟨p,pp,q,qq,pair⟩ := (prod.pair r).mp rr.1
      exact ⟨r,⟨rr.1,rr.2.1,(Prod_d.pair_order_l Z prod rr.1 rr.1 pair pair).mpr
        ⟨po.refl p pp,qo.refl q qq⟩⟩,(dr r).mpr ⟨rr.1,.inr (fun s sc sr dis=>bad ⟨s,sc,sr,dis⟩)⟩⟩
  obtain ⟨c,cc,cd⟩ := pairgen.meets c₀ cg D co
  have cc' := cc
  obtain ⟨p,q,pg,qh,pair⟩ := cc
  have cC := (pairgen.proper c cc').1
  have nd : ¬ GroundDiscord X P Q Y N V W c := by
    rintro ⟨a,ax,p',pp,q',qq,pair',h⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact h.elim (fun ⟨ap,aq⟩=>wt a q ax qh aq (yt a p ax pg ap))
      (fun ⟨ap,aq⟩=>nt a p ax pg ap (vt a q ax qh aq))
  have lock : ∀ s,M.mem s C → Rd_entry_d s c L → ¬ GroundDiscord X P Q Y N V W s :=
    ((dr c).mp cd).2.elim (fun h=>(nd h).elim) id
  obtainₛ B,br := ⟪a ∈ X | ∃ r ∈ P, rd_entry0_sat_l(r,p,R) ∧ rd_entry0_sat_l(a,r,Y)⟫ using I
  refine ⟨B,fun a=> (br a).trans (and_congr_right ?_)⟩
  intro ax
  constructor
  · rintro ⟨r,rp,rle,ar⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨s,sh,sle,dec⟩ := generic_decision_below Z qo hh right qh ax
    have bs : Rd_entry_d a s W := dec.elim (fun av=>(no (vt a s ax sh av)).elim) id
    obtain ⟨u,up⟩ := I.total r s
    have uc := (prod.pair u).mpr ⟨r,rp,s,(hh.proper s sh).1,up⟩
    exact lock u uc ((Prod_d.pair_order_l Z prod uc cC up pair).mpr ⟨rle,sle⟩)
      ⟨a,ax,r,rp,s,(hh.proper s sh).1,up,.inl ⟨ar,bs⟩⟩
  · intro yes
    obtain ⟨r,rg,rle,dec⟩ := generic_decision_below Z po gg left pg ax
    exact ⟨r,(gg.proper r rg).1,rle,dec.elim id (fun an=>(nt a r ax rg an yes).elim)⟩
#print axioms product_decision_intersection
end UltimateL.RouteCol
