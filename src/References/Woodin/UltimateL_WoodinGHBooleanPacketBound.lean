import UltimateL_WoodinGHInfinitaryPayload
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.Aleph.Multiplication

/-! Keep the literal Boolean packet within a specified infinite initial
ordinal. All coordinate pairing and finite-word coding are the project's
existing absolute codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem square_of_small_ordinal {w κ s Q : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (wk : M.mem w κ) (sk : M.mem s κ)
    (prod : M.IsCartesianProduct J Q s s) :
    ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual J Q μ := by
  have os := inf.1.1.mem sk
  obtain ⟨b,bk,ob,sb,wb⟩ : ∃ b, M.mem b κ ∧ M.IsOrdinal b ∧
      M.MemberSubset s b ∧ M.MemberSubset w b := by
    rcases KP.ordinal_trichotomy_l K os (hw.isOrdinal K) with e|lt|gt
    · exact ⟨w,wk,hw.isOrdinal K,e ▸ (fun _ h => h),(fun _ h => h)⟩
    · exact ⟨w,wk,hw.isOrdinal K,(hw.isOrdinal K).transitive.memberSubset lt,(fun _ h => h)⟩
    · exact ⟨s,sk,os,(fun _ h => h),os.transitive.memberSubset gt⟩
  obtain ⟨ν,hν,_⟩ := ZF.ordinalCardinal_existsUnique Z J ob
  have nk : M.mem ν κ := by
    rcases KP.ordinal_trichotomy_l K hν.1.1 ob with e|lt|gt
    · exact e.symm ▸ bk
    · exact inf.1.1.transitive _ bk _ lt
    · exact (hν.1.2 b gt (hν.2.symm Z J)).elim
  obtain ⟨_,bν⟩ := hν.2.symm Z J
  obtain ⟨_,w_b⟩ := ZF.exists_inclusionInjection Z J wb
  obtain ⟨_,s_b⟩ := ZF.exists_inclusionInjection Z J sb
  have iν : M.IsInfiniteCardinal J w ν :=
    ⟨hν.1,ZF.exists_compositionInjection Z J w_b bν.1⟩
  have sn : M.CardinalLessOrEqual J s ν :=
    ZF.exists_compositionInjection Z J s_b bν.1
  exact ⟨ν,nk,ZF.infinite_product_l J Z hw iν sn sn prod⟩
private theorem successor_square_below {w κ m s Q : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (wk : M.mem w κ) (mk : M.mem m κ) (su : M.SuccessorOf s m)
    (prod : M.IsCartesianProduct J Q s s) :
    ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual J Q μ := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨u,uk,mu⟩ := lim.2.2 m mk
  have os := KP.successor_isOrdinal K (inf.1.1.mem mk) su
  have sk : M.mem s κ := by
    rcases KP.ordinal_trichotomy_l K os (inf.1.1.mem uk) with e|lt|gt
    · exact e.symm ▸ uk
    · exact inf.1.1.transitive _ uk _ lt
    · rcases (su u).mp gt with um|e
      · exact (KP.mem_irrefl_d K u ((inf.1.1.mem uk).transitive m mu u um)).elim
      · have eq := Z.1.eq_of_same_members u m e
        exact (KP.mem_irrefl_d K m (eq ▸ mu)).elim
  exact square_of_small_ordinal Z hw inf wk sk prod

theorem gh_ordinal_pair_below_infinite_cardinal {w κ a b c : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (wk : M.mem w κ) (ak : M.mem a κ) (bk : M.mem b κ)
    (pair : Oc_pair_d J a b c) : M.mem c κ := by
  obtain ⟨ord,ty,_⟩ := ZF.canonicalOrdinalPairOrderType_existsUnique Z J inf.1.1
  have oo := ty.isOrdinal Z J
  obtain ⟨C,R,hr,wo,F,hF,range⟩ := ty
  obtain ⟨t,p,hp,hc⟩ := pair
  have px := (hr.1 p).mpr ⟨a,ak,b,bk,hp⟩
  have entry := oc_at_function_l J Z inf.1.1 hr hF px hc
  have co : M.mem c ord := (range c).mpr ⟨p,entry⟩
  by_cases good : M.mem c κ
  · exact good
  · have bad := good
    have ko : M.mem κ ord := by
      rcases KP.ordinal_trichotomy_l K (oo.mem co) inf.1.1 with e|lt|gt
      · exact e ▸ co
      · exact (bad lt).elim
      · exact oo.transitive _ co _ gt
    have ty' : M.IsCanonicalOrdinalPairOrderType J ord κ := ⟨C,R,hr,wo,F,hF,range⟩
    obtain ⟨m,s,Q,P,mk,su,prod,sub,eq⟩ :=
      ty'.member_equinumerous_predecessorSet_boundedByMaximumSquare Z J inf.1.1 ko
    obtain ⟨μ,μk,Qμ⟩ := successor_square_below Z hw inf wk mk su prod
    obtain ⟨_,kp⟩ := eq.symm Z J
    obtain ⟨_,pq⟩ := ZF.exists_inclusionInjection Z J sub
    obtain ⟨_,qm⟩ := Qμ
    obtain ⟨_,kq⟩ := ZF.exists_compositionInjection Z J kp.1 pq
    exact (ZF.cardinal_not_le_member_l J Z inf.1 μk
      (ZF.exists_compositionInjection Z J kq qm)).elim


/-- The same canonical pair code on a bounded square has a uniform
strict bound in the containing infinite initial ordinal. -/
theorem gh_ordinal_pair_uniform_bound {w κ α : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (wk : M.mem w κ) (ak : M.mem α κ) :
    ∃ β, M.mem β κ ∧ M.IsOrdinal β ∧
      ∀ a b c, M.mem a α → M.mem b α → Oc_pair_d J a b c → M.mem c β := by
  have oa := inf.1.1.mem ak
  obtain ⟨ord,ty,_⟩ := ZF.canonicalOrdinalPairOrderType_existsUnique Z J oa
  have oo := ty.isOrdinal Z J
  obtain ⟨Q,prod,eq⟩ := ty.equinumerous Z J
  obtain ⟨μ,μk,Qμ⟩ := square_of_small_ordinal Z hw inf wk ak prod
  obtain ⟨_,oQ⟩ := eq.symm Z J
  obtain ⟨_,Qm⟩ := Qμ
  obtain ⟨_,om⟩ := ZF.exists_compositionInjection Z J oQ.1 Qm
  have ok : M.mem ord κ := by
    rcases KP.ordinal_trichotomy_l K oo inf.1.1 with e|lt|gt
    · exact (ZF.cardinal_not_le_member_l J Z inf.1 μk ⟨_,e ▸ om⟩).elim
    · exact lt
    · obtain ⟨_,io⟩ := ZF.exists_inclusionInjection Z J (oo.transitive.memberSubset gt)
      exact (ZF.cardinal_not_le_member_l J Z inf.1 μk
        (ZF.exists_compositionInjection Z J io om)).elim
  obtain ⟨C,R,hr,wo,F,hF,range⟩ := ty
  refine ⟨ord,ok,oo,?_⟩
  intro a b c aa ba pair
  obtain ⟨t,p,hp,hc⟩ := pair
  have px := (hr.1 p).mpr ⟨a,aa,b,ba,hp⟩
  exact (range c).mpr ⟨p,oc_at_function_l J Z oa hr hF px hc⟩

private theorem pair_inputs_in_one_bound {w κ a b : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (ak : M.mem a κ) (bk : M.mem b κ) :
    ∃ α, M.mem α κ ∧ M.mem a α ∧ M.mem b α := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  rcases KP.ordinal_trichotomy_l K (inf.1.1.mem ak) (inf.1.1.mem bk) with e|lt|gt
  · obtain ⟨α,αk,aα⟩ := lim.2.2 a ak
    exact ⟨α,αk,aα,e ▸ aα⟩
  · obtain ⟨α,αk,bα⟩ := lim.2.2 b bk
    exact ⟨α,αk,(inf.1.1.mem αk).transitive b bα a lt,bα⟩
  · obtain ⟨α,αk,aα⟩ := lim.2.2 a ak
    exact ⟨α,αk,aα,(inf.1.1.mem αk).transitive a aα b gt⟩

private theorem bounded_duo {w z κ A B a b : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w) (inf : M.IsInfiniteCardinal J w κ)
    (wk : M.mem w κ) (ak : M.mem a κ) (bk : M.mem b κ)
    (asub : M.MemberSubset A a) (bsub : M.MemberSubset B b) :
    ∃ τ C, M.mem τ κ ∧ M.MemberSubset C τ ∧ GhOrdDuo Z z w C A B := by
  obtain ⟨α,αk,aa,ba⟩ := pair_inputs_in_one_bound Z hw inf ak bk
  obtain ⟨β,βk,αb,wb⟩ := pair_inputs_in_one_bound Z hw inf αk wk
  have oβ := inf.1.1.mem βk
  have aβ := oβ.transitive _ αb _ aa
  have bβ := oβ.transitive _ αb _ ba
  have zβ := oβ.transitive _ wb _ zw
  obtain ⟨τ,τk,_,bound⟩ := gh_ordinal_pair_uniform_bound Z hw inf wk βk
  obtain ⟨C,_,law⟩ := gh_duo Z hw zw
    (fun i ia => (inf.1.1.mem ak).mem (asub i ia))
    (fun i ib => (inf.1.1.mem bk).mem (bsub i ib))
  obtainₛ D,cut := ⟪j ∈ C | j ∈ τ⟫
  refine ⟨τ,D,τk,fun j jd => ((cut j).mp jd).2,?_,?_⟩
  · intro i
    constructor
    · intro ia
      obtain ⟨j,jc,pair⟩ := (law.1 i).mp ia
      have iβ := oβ.transitive a aβ i (asub i ia)
      exact ⟨j,(cut j).mpr ⟨jc,bound z i j zβ iβ pair⟩,pair⟩
    · rintro ⟨j,jd,pair⟩
      exact (law.1 i).mpr ⟨j,((cut j).mp jd).1,pair⟩
  · intro i
    constructor
    · intro ib
      obtain ⟨j,jc,pair⟩ := (law.2 i).mp ib
      have iβ := oβ.transitive b bβ i (bsub i ib)
      exact ⟨j,(cut j).mpr ⟨jc,bound w i j wb iβ pair⟩,pair⟩
    · rintro ⟨j,jd,pair⟩
      exact (law.2 i).mpr ⟨j,((cut j).mp jd).1,pair⟩

private theorem edge_codes_bound {l r : Bool} {w α τ A B C H : M.Domain}
    (bound : ∀ a b c, M.mem a α → M.mem b α → Oc_pair_d J a b c → M.mem c τ)
    (left : ∀ a i, M.mem a A → GhAddr Z l w a i → M.mem i α)
    (right : ∀ b i, M.mem b B → GhAddr Z r w b i → M.mem i α)
    (spec : GhEdgeSpec Z l r w A B C H) : M.MemberSubset C τ := by
  intro j jc
  obtain ⟨p,ph,a,b,u,v,hp,au,bv,uv⟩ := (spec.2 j).mp jc
  obtain ⟨a',aa,b',bb,pp⟩ := spec.1 p ph
  obtain ⟨rfl,rfl⟩ := J.injective hp pp
  exact bound u v j (left a u aa au) (right b v bb bv) uv


/-- Produce the original compressed Boolean packet strictly bounded in
any infinite cardinal κ above the actual rank bound and mode. The same
literal row, prefix tables, and ambient decoder are preserved. -/
theorem gh_boolean_packet_bounded {w z κ Words m δ X H L B q C D : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w)
    (inf : M.IsInfiniteCardinal J w κ) (wk : M.mem w κ)
    (mk : M.mem m κ) (δk : M.mem δ κ)
    (fs : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words X H L B q)
    (ct : GhPrefixTable (M:=M) Words C) (dt : GhPrefixTable (M:=M) Words D) :
    ∃ τ P, M.mem τ κ ∧ M.IsOrdinal τ ∧ M.MemberSubset P τ ∧
      GhBooleanPacket Z w z Words P m δ X H L B q C D := by
  have od := inf.1.1.mem δk
  have ord : GhAddrDomain Z false w δ := od
  have seq : GhAddrDomain Z true w Words := fs
  have xs := row.graph.nodes
  obtain ⟨α,αk,δα,wα⟩ := pair_inputs_in_one_bound Z hw inf δk wk
  obtain ⟨β,βk,_,bound⟩ := gh_ordinal_pair_uniform_bound Z hw inf wk αk
  have lo a i (aδ : M.mem a δ) (code : GhAddr Z false w a i) : M.mem i α :=
    (show a=i from code) ▸ ((inf.1.1.mem αk).transitive _ δα _ aδ)
  have lw a i (aw : M.mem a Words) (code : GhAddr Z true w a i) : M.mem i α := by
    obtain ⟨n,nw,f⟩ := (fs a).mp aw
    exact (inf.1.1.mem αk).transitive w wα i
      (oc_seq_natural_l J Z hw f code)
  obtain ⟨h,_,hs⟩ := gh_field_encode Z hw ord ord (H:=H) (by
    intro t th
    obtain ⟨v,vx,u,ux,pr⟩ := row.graph.edges t th
    exact ⟨v,xs v vx,u,xs u ux,pr⟩)
  obtain ⟨f,_,bf⟩ := gh_field_encode Z hw ord seq (H:=B) (by
    intro t tb
    obtain ⟨u,ux,v,vs,pr⟩ := row.graph.labels t tb
    exact ⟨u,xs u ux,v,vs,pr⟩)
  obtain ⟨g,_,qg⟩ := gh_field_encode Z hw ord ord (H:=q) (by
    intro t tq
    obtain ⟨i,id',u,ux,pr⟩ := row.table t tq
    exact ⟨i,id',u,xs u ux,pr⟩)
  obtain ⟨j,_,cj⟩ := gh_field_encode Z hw seq seq ct
  obtain ⟨k,_,dk⟩ := gh_field_encode Z hw seq seq dt
  have hβ := edge_codes_bound Z bound lo lo hs
  have fβ := edge_codes_bound Z bound lo lw bf
  have gβ := edge_codes_bound Z bound lo lo qg
  have jβ := edge_codes_bound Z bound lw lw cj
  have kβ := edge_codes_bound Z bound lw lw dk
  have lδ : M.MemberSubset L δ := fun i il => xs i (row.graph.neg i il)
  obtain ⟨aτ,a,ak,asub,a4⟩ := bounded_duo Z hw zw inf wk δk δk
    (show M.MemberSubset δ δ from fun _ h => h) xs
  obtain ⟨bτ,b,bk,bsub,a5⟩ := bounded_duo Z hw zw inf wk δk βk lδ hβ
  obtain ⟨cτ,c,ck,csub,a6⟩ := bounded_duo Z hw zw inf wk βk βk fβ gβ
  obtain ⟨dτ,d,dk',dsub,a7⟩ := bounded_duo Z hw zw inf wk βk βk jβ kβ
  obtain ⟨Vτ,V,Vk,Vsub,a2⟩ := bounded_duo Z hw zw inf wk ak bk asub bsub
  obtain ⟨Tτ,T,Tk,Tsub,a3⟩ := bounded_duo Z hw zw inf wk ck dk' csub dsub
  obtain ⟨Uτ,U,Uk,Usub,a1⟩ := bounded_duo Z hw zw inf wk Vk Tk Vsub Tsub
  obtain ⟨τ,P,τk,psub,a0⟩ := bounded_duo Z hw zw inf wk mk Uk
    (show M.MemberSubset m m from fun _ h => h) Usub
  exact ⟨τ,P,τk,inf.1.1.mem τk,psub,U,V,T,a,b,c,d,h,f,g,j,k,a0,a1,a2,a3,a4,a5,a6,a7,
    hs,bf,qg,cj,dk⟩

/-- Read back each *literal* packet field in an existing seed model
that contains P. In particular no replacement of the parameter S is
needed when P is already in L[S]. -/
theorem gh_boolean_packet_fields_in_seed {w z Words P m δ X H L B q C D S A₀ : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ i, ¬ M.mem i z)
    (fs : Fseq_space_d J w w Words) (od : M.IsOrdinal δ)
    (base : Seed (M:=M) S S A₀) (inside : La_d A₀ P)
    (packet : GhBooleanPacket Z w z Words P m δ X H L B q C D) :
    La_d A₀ Words ∧ La_d A₀ X ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ B ∧ La_d A₀ q ∧
      La_d A₀ C ∧ La_d A₀ D := by
  let N := relativeModel Z A₀
  let W := la_model_zf_l A₀ Z base.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let inner := la_inner_l Z base.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  let p : N.Domain := ⟨P,inside⟩
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have hv' := image_omega_kp_l e.map e.inj e.full W K hv
  have same : e.map v=w := hv'.eq_l Z.1 hw
  obtain ⟨o,ho,_⟩ := hv.1.1
  have zero : e.map o=z := Z.1.eq_of_empty_l
    (fun i hi => ((e.full o i).mp hi).elim fun b h => ho b h.1) hz
  obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l I W hv v
  have ff' := image_fseq_l W Z e.map e.inj e.full hv hv' ff
  rw [same] at ff'
  have seq : e.map f=Words := Z.1.eq_of_same_members _ _ fun t => (ff' t).trans (fs t).symm
  obtain ⟨m',δ',X',H',L',B',q',C',D',em,eδ,eX,eH,eL,eB,eq,eC,eD,_⟩ :=
    gh_boolean_packet_pull Z W e inner (v:=v) (o:=o) (s:=f) (p:=p)
      (m:=m) (δ:=δ) (X:=X) (H:=H) (L:=L) (B:=B) (q:=q) (C:=C) (D:=D) hv ff od
      (by simpa only [same,zero,seq] using packet)
  exact ⟨seq ▸ f.property,eX ▸ X'.property,eH ▸ H'.property,eL ▸ L'.property,
    eB ▸ B'.property,eq ▸ q'.property,eC ▸ C'.property,eD ▸ D'.property⟩

/-- The actual bounded pure parameter for the original row can itself be
used as the one fixed seed parameter in the subsequent Larson route.
This does not claim that the S-degree of that parameter is nonmaximal. -/
theorem gh_bounded_boolean_packet_seed {w z κ Words m δ X H L B q C D : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (inf : M.IsInfiniteCardinal J w κ) (wk : M.mem w κ)
    (mk : M.mem m κ) (δk : M.mem δ κ)
    (fs : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words X H L B q)
    (ct : GhPrefixTable (M:=M) Words C) (dt : GhPrefixTable (M:=M) Words D) :
    ∃ τ P A₀, M.mem τ κ ∧ M.IsOrdinal τ ∧ M.MemberSubset P τ ∧
      GhBooleanPacket Z w z Words P m δ X H L B q C D ∧ Seed (M:=M) P P A₀ ∧
      La_d A₀ Words ∧ La_d A₀ X ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ B ∧ La_d A₀ q ∧
      La_d A₀ C ∧ La_d A₀ D := by
  obtain ⟨τ,P,τk,ot,sub,packet⟩ := gh_boolean_packet_bounded Z hw zw inf wk mk δk fs row ct dt
  obtain ⟨A₀,base⟩ := seed_exists Z P P
  exact ⟨τ,P,A₀,τk,ot,sub,packet,base,
    gh_boolean_packet_fields_in_seed Z hw hz fs (inf.1.1.mem δk) base (base.contains_left Z) packet⟩

#print axioms gh_boolean_packet_bounded
#print axioms gh_boolean_packet_fields_in_seed
#print axioms gh_bounded_boolean_packet_seed
#print axioms gh_ordinal_pair_uniform_bound
#print axioms gh_ordinal_pair_below_infinite_cardinal
end UltimateL.Intro.RankMarker