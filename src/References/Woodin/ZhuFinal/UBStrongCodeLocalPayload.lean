import UBStrongCodeLocalTyped
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

structure VpPortableCode (w R A cf d h a b l z E T : M.Domain) : Prop where
  tuple : VpLocalTuple cf d a b l z E T
  sa : M.MemberSubset a h
  sb : M.MemberSubset b h
  za : M.mem z a
  bottom : ∀ i,M.mem i a → Rd_entry_d i z l → i=z
  digits : ∀ i k,Rd_entry_d i k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m
  sound : ∀ y,M.mem y R → VpIndexOutput a b l z E T y → M.mem y A
  complete : ∀ y,M.mem y A → M.mem y d → VpIndexOutput a b l z E T y

/-- The actual packed code already in the degree-indexed graph has
its genuine Hartogs bounds and both directions needed for the game:
external soundness and output coverage of every local payoff real. -/
theorem vp_local_portable_code {w R S A D B F I C₀ C₁ cf h d : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R)
    (ss : ∀ α,M.mem α S → M.IsOrdinal α)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (space : RelDegreeSpace R S D) (cut : VpCutGraph Z S D B F)
    (cg : VpRelativeCodeGraph Z S A w D C₀ I C₁ cf)
    (da : Rd_entry_d d h F) (non : ∃ y,M.mem y A ∧ M.mem y d) :
    ∃ a b l z E T,VpPortableCode w R A cf d h a b l z E T := by
  have dd := cut.1.input_mem_of_pairMember da
  obtain ⟨x,xr,degree⟩ := (space d).mp dd
  obtain ⟨T₀,seed⟩ := seed_exists Z S d
  let N := relativeModel Z T₀
  let W := la_model_zf_l T₀ Z seed.transitive
  let K₀ := ZF.modelsKP W
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨s,v,r,A',es,ev,er,br,bs,trace,bp⟩ := vp_local_payoff Z real sub xr degree seed φ closed pay
  obtain ⟨c,_,dc⟩ := cg.2.1.2.2 d dd
  obtain ⟨v',A'',c',ev',dA'',ec',code⟩ := cg.2.2 d c dc T₀ seed
  have eeV : v'=v := Subtype.ext (ev'.trans ev.symm)
  subst v'
  have eeA : A''=A' := Subtype.ext (Z.1.eq_of_same_members _ _ fun y=>(cg.1.2 d A''.val dA'' y).trans (trace y).symm)
  subst A''
  have es' : s=(⟨S,seed.contains_left Z⟩ : N.Domain) := Subtype.ext es
  subst s
  obtain ⟨y,ya,yd⟩ := non
  obtain ⟨y',y'A',_⟩ := (e.full A' y).mp ((trace y).mpr ⟨ya,yd⟩)
  rcases code with ⟨empty,_⟩|⟨_,a,b,l,z,E,U,tuple,canon⟩
  · exact (empty y' y'A').elim
  obtain ⟨h',eh',hc⟩ := cut.2 d h da T₀ seed
  have er' : r=(⟨d,seed.contains_right Z⟩ : N.Domain) := Subtype.ext er
  subst r
  have ah := vp_code_below_hartogs W bs hc canon
  have typed := vp_canonical_code_typed W canon
  have oa := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp typed.1
  have ob := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp typed.2.1
  have oh := (vp_relative_cut_ordinal Z cut da).1
  have sa : M.MemberSubset a.val h := fun i ia=>oh.transitive a.val (eh' ▸ e.mem.mpr ah.1) i ia
  have sb : M.MemberSubset b.val h := fun i ib=>oh.transitive b.val (eh' ▸ e.mem.mpr ah.2) i ib
  have localTuple : VpLocalTuple cf d a.val b.val l.val z.val E.val U.val := by
    obtain ⟨t1,t2,t3,t4,p,p1,p2,p3,p4⟩ := tuple
    exact ⟨c,dc,t1.val,t2.val,t3.val,t4.val,ec' ▸ image_kpair_l e.map e.full p,
      image_kpair_l e.map e.full p1,image_kpair_l e.map e.full p2,image_kpair_l e.map e.full p3,image_kpair_l e.map e.full p4⟩
  have sOrd α (ha : N.mem α (⟨S,seed.contains_left Z⟩ : N.Domain)) : N.IsOrdinal α :=
    (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr (ss α.val ha)
  have od := vp_payoff_od W (⟨S,seed.contains_left Z⟩ : N.Domain) br bs φ closed bp
  have allOrd α (oa : M.IsOrdinal α) : ∃ a:N.Domain,N.IsOrdinal a ∧ e.map a=α := by
    let a : N.Domain := ⟨α,la_ordinal_l T₀ (ZF.models_kpi_l Z) seed.transitive oa⟩
    exact ⟨a,(KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr oa,rfl⟩
  obtain ⟨a',b',l',z',E',U',canon',output⟩ := vp_canonical_code_unbounded W
    (⟨S,seed.contains_left Z⟩ : N.Domain) br bs od ⟨y',y'A'⟩ sOrd φ closed bp
  obtain ⟨ea,eb,el,ez,eE,eU⟩ := vp_canonical_code_unique W (⟨S,seed.contains_left Z⟩ : N.Domain) canon' canon
  subst a' b' l' z' E' U'
  refine ⟨a.val,b.val,l.val,z.val,E.val,U.val,localTuple,sa,sb,e.mem.mpr typed.2.2.1,?_,?_,?_,?_⟩
  · intro i ia iz
    obtain ⟨i',i'a,rfl⟩ := (e.full a i).mp ia
    exact congrArg e.map (typed.2.2.2.1 i' i'a
      ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 i' z l).mpr iz))
  · intro i k ik
    obtain ⟨i',k',ik',eqI,eqK⟩ := image_entry_pull_l K₀ Z.1 e.map e.inj e.full ik
    obtain ⟨n,m,nw,mw,pair⟩ := typed.2.2.2.2 i' k' ik'
    change k'.val=k at eqK
    exact ⟨n.val,m.val,ev ▸ e.mem.mpr nw,ev ▸ e.mem.mpr mw,eqK ▸ image_kpair_l e.map e.full pair⟩
  · intro y yr out
    exact (pay y yr).mpr (vp_external_index_sound Z W e allOrd br bs od ⟨y',y'A'⟩ sOrd canon φ closed bp out)
  · intro y ya yd
    obtain ⟨u,ua,eu⟩ := (e.full A' y).mp ((trace y).mpr ⟨ya,yd⟩)
    exact eu ▸ vp_index_output_image Z W e ((output u).mp ua)

#print axioms vp_local_portable_code
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
