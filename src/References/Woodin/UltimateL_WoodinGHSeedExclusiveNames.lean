import UltimateL_WoodinGHSeedFiniteColumns
import UltimateL_WoodinGHClopenAnchorSource
import UltimateL_WoodinGHAnchorDispatch

/-! Construct the exact exclusive name map needed by the finite seed
extension, rather than assuming that the full source has these fibres. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 950000 in
theorem gh_dispatch_exclusive_map {w R f g V S L H G d h : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lr : M.MemberSubset L R) (oh : Fn0_d w w h)
    (outside : ∀ {p a}, M.mem p R → GhCodePair w f g p h a → ¬ M.mem a L)
    (sv : M.MemberSubset S V) (dv : M.mem d V) (ds : ¬ M.mem d S)
    (hf : M.IsSetFunctionFromTo J H L S) (hs : M.IsSetSurjectiveOnto J H L S)
    (gf : M.IsSetFunctionFromTo J G R V) (gs : M.IsSetSurjectiveOnto J G R V) :
    ∃ F, M.IsSetFunctionFromTo J F R V ∧ M.IsSetSurjectiveOnto J F R V ∧
      (∀ a x, Rd_entry_d a x H → Rd_entry_d a x F) ∧
      (∀ a x, Rd_entry_d a x F → (M.mem a L ↔ M.mem x S)) := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have unique {a x y} (ax : GhOutsideRead (M := M) w R f g h S G a x)
      (ay : GhOutsideRead (M := M) w R f g h S G a y) : x = y := by
    obtain ⟨_,p,pr,pa,px⟩ := ax
    obtain ⟨_,q,qr,qa,qy⟩ := ay
    obtain rfl := (gh_codePair_inj Z idx (rf _ pr) oh (rf _ qr) oh pa qa).1
    exact gf.1.2 p x y px qy
  obtainₛ (point) F,ff,read := ⟪a ∈ R ↦ v ∈ V | GhLayerDispatch(w,R,f,g,h,V,S,L,H,G,d,a,v)⟫ using J
  case value =>
    intro a _
    by_cases al : M.mem a L
    · obtain ⟨v,vs,av⟩ := hf.2.2 a al
      refine ⟨v,sv _ vs,.inl ⟨al,av⟩,?_⟩
      rintro y (⟨_,ay⟩|⟨n,_⟩|⟨n,_⟩)
      · exact hf.1.2 a v y av ay
      · exact (n al).elim
      · exact (n al).elim
    by_cases hit : ∃ y, M.mem y V ∧ GhOutsideRead (M := M) w R f g h S G a y
    · obtain ⟨v,vv,av⟩ := hit
      refine ⟨v,vv,.inr (.inl ⟨al,av⟩),?_⟩
      rintro y (⟨n,_⟩|⟨_,ay⟩|⟨_,n,_⟩)
      · exact (al n).elim
      · exact unique av ay
      · exact (n ⟨v,vv,av⟩).elim
    refine ⟨d,dv,.inr (.inr ⟨al,hit,rfl⟩),?_⟩
    rintro y (⟨n,_⟩|⟨_,ax⟩|⟨_,_,eq⟩)
    · exact (al n).elim
    · obtain ⟨_,p,_,_,py⟩ := show GhOutsideRead (M := M) w R f g h S G a y from ax
      exact (hit ⟨y,gf.output_mem_of_pairMember py,ax⟩).elim
    · exact eq.symm
  have up a x (ax : Rd_entry_d a x H) : Rd_entry_d a x F :=
    (read a x).mpr ⟨(lr a (hf.input_mem_of_pairMember ax)),.inl ⟨hf.input_mem_of_pairMember ax,ax⟩⟩
  refine ⟨F,ff,?_,up,?_⟩
  · intro v vv
    by_cases vs : M.mem v S
    · obtain ⟨a,al,av⟩ := hs v vs
      exact ⟨a,(lr _ al),up a v av⟩
    obtain ⟨p,pr,pv⟩ := gs v vv
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf p pr) oh
    have ar := (real.2 a).mpr (fn0_function_l K pa.1)
    exact ⟨a,ar,(read a v).mpr ⟨ar,.inr (.inl ⟨outside pr pa,vs,p,pr,pa,pv⟩)⟩⟩
  · intro a x ax
    rcases ((read a x).mp ax).2 with ⟨al,hx⟩|⟨al,hx⟩|⟨al,_,rfl⟩
    · exact ⟨fun _ => hf.output_mem_of_pairMember hx,fun _ => al⟩
    · exact iff_of_false al hx.1
    · exact iff_of_false al ds

set_predicate GhSeedNameRead / ghSeedNameRead_m (L H q₀ q₁ q₂ q₃ v₀ v₁ v₂ v₃ a x) in M :=
  ⟪(a ∈ L ∧ rd_entry0_sat_l(a,x,H)) ∨
    (GhEqual(a,q₀) ∧ GhEqual(x,v₀)) ∨ (GhEqual(a,q₁) ∧ GhEqual(x,v₁)) ∨
    (GhEqual(a,q₂) ∧ GhEqual(x,v₂)) ∨ (GhEqual(a,q₃) ∧ GhEqual(x,v₃))⟫

set_option maxHeartbeats 2100000 in
theorem gh_seed_exclusive_names {w R f g U L H W V G d : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lr : ∀ a, M.mem a L → M.mem a R ∧ GhAnchorBaseLabel (M := M) w R f g a)
    (hf : M.IsSetFunctionFromTo J H L U) (hs : M.IsSetSurjectiveOnto J H L U)
    (gf : M.IsSetFunctionFromTo J G R V) (gs : M.IsSetSurjectiveOnto J G R V)
    (vals : Fin 4 → M.Domain) (shape : ∀ x, M.mem x W ↔ M.mem x U ∨ ∃ i, x = vals i)
    (wv : M.MemberSubset W V) (dv : M.mem d V) (dw : ¬ M.mem d W) :
    ∃ F, M.IsSetFunctionFromTo J F R V ∧ M.IsSetSurjectiveOnto J F R V ∧
      (∀ a x, Rd_entry_d a x H → Rd_entry_d a x F) ∧
      (∀ a x, Rd_entry_d a x F → M.mem x U → M.mem a L) ∧
      ∃ q : Fin 4 → M.Domain, (∀ i, M.mem (q i) R) ∧
        (∀ i, Rd_entry_d (q i) (vals i) F) ∧
        (∀ a i, Rd_entry_d a (vals i) F → M.mem a L ∨ ∃ j, a = q j) := by
  classical
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  obtain ⟨i,d₀,k₀,h₀,iw,hw,itf,itg,dk,dn,kn⟩ := gh_index_third_digit Z real.1 idx
  obtain ⟨t,tf,it,tnf⟩ := gh_auxiliary_low_tag Z real.1 idx.fst iw itf
  obtain ⟨s,sf₀,sv⟩ := ZF.exists_constantFunction Z J (source := w) hw
  have sf := fn0_of_function_l K sf₀
  have ish := (sv i h₀).mpr ⟨iw,rfl⟩
  have tng : t ≠ g := fun eq => dk ((fn0_function_l K idx.snd).1.2 i d₀ k₀ (eq ▸ it) itg)
  have snf : s ≠ f := fun eq => dn ((fn0_function_l K idx.fst).1.2 i d₀ h₀ itf (eq ▸ ish))
  have sng : s ≠ g := fun eq => kn ((fn0_function_l K idx.snd).1.2 i k₀ h₀ itg (eq ▸ ish))
  have snt : s ≠ t := fun eq => dn ((fn0_function_l K tf).1.2 i d₀ h₀ it (eq ▸ ish))
  have fresh (j : Fin 4) : ∃ a, M.mem a R ∧ ¬ M.mem a L ∧
      ∃ b, M.mem b R ∧ Rd_entry_d b (vals j) G ∧ GhCodePair w f g b t a := by
    obtain ⟨b,br,bv⟩ := gs (vals j) (wv _ ((shape _).mpr (.inr ⟨j,rfl⟩)))
    obtain ⟨a,p⟩ := gh_codePair_exists Z real.1 idx (rf b br) tf
    refine ⟨a,fr a p.1,?_,b,br,bv,p⟩
    intro al
    rcases (lr a al).2 with ⟨c,cr,e⟩|⟨c,cr,e⟩
    · exact tnf (gh_codePair_inj Z idx (rf _ br) tf (rf _ cr) idx.fst p e).2
    · exact tng (gh_codePair_inj Z idx (rf _ br) tf (rf _ cr) idx.snd p e).2
  have select (j : Fin 4) : ∃ a, M.mem a R ∧
      (if M.mem (vals j) U then M.mem a L ∧ Rd_entry_d a (vals j) H else
        ¬ M.mem a L ∧ ∃ b, M.mem b R ∧ Rd_entry_d b (vals j) G ∧ GhCodePair w f g b t a) := by
    by_cases old : M.mem (vals j) U
    · obtain ⟨a,al,av⟩ := hs _ old
      exact ⟨a,(lr a al).1,by simpa only [ite_eq_left old] using And.intro al (show Rd_entry_d a (vals j) H from av)⟩
    · obtain ⟨a,ar,na,k⟩ := fresh j
      exact ⟨a,ar,by simpa only [ite_eq_right old] using And.intro na k⟩
  let q j := Classical.choose (select j)
  have qr j : M.mem (q j) R := (Classical.choose_spec (select j)).1
  have old j (u : M.mem (vals j) U) : M.mem (q j) L ∧ Rd_entry_d (q j) (vals j) H := by
    simpa only [q, ite_eq_left u] using (Classical.choose_spec (select j)).2
  have new j (u : ¬ M.mem (vals j) U) : ¬ M.mem (q j) L ∧
      ∃ b, M.mem b R ∧ Rd_entry_d b (vals j) G ∧ GhCodePair w f g b t (q j) := by
    simpa only [q, ite_eq_right u] using (Classical.choose_spec (select j)).2
  have matchOld a x j (ax : Rd_entry_d a x H) (eq : a = q j) : x = vals j := by
    subst a
    by_cases v : M.mem (vals j) U
    · exact hf.1.2 _ _ _ ax (old j v).2
    · exact ((new j v).1 (hf.input_mem_of_pairMember ax)).elim
  have matchNew j k (e : q j = q k) : vals j = vals k := by
    by_cases ju : M.mem (vals j) U
    · exact matchOld _ _ k (old j ju).2 e
    by_cases ku : M.mem (vals k) U
    · exact (matchOld _ _ j (old k ku).2 e.symm).symm
    obtain ⟨_,a,ar,av,p⟩ := new j ju
    obtain ⟨_,b,br,bv,p'⟩ := new k ku
    have ab := (gh_codePair_inj Z idx (rf _ ar) tf (rf _ br) tf p (e.symm ▸ p')).1
    exact gf.1.2 a _ _ av (ab.symm ▸ bv)
  let q₀ := q 0
  let q₁ := q 1
  let q₂ := q 2
  let q₃ := q 3
  let v₀ := vals 0
  let v₁ := vals 1
  let v₂ := vals 2
  let v₃ := vals 3
  obtainₛ U₁,u₁ := ⟪{q₀,q₁}⟫
  obtainₛ U₂,u₂ := ⟪{q₂,q₃}⟫
  obtainₛ L₁,ll₁ := ⟪L ∪ U₁⟫
  obtainₛ L₂,ll₂ := ⟪L₁ ∪ U₂⟫
  have domain a : M.mem a L₂ ↔ M.mem a L ∨ ∃ j, a = q j := by
    rw [ll₂,ll₁,u₁,u₂]
    constructor
    · rintro ((al|a₀|a₁)|a₂|a₃)
      · exact .inl al
      · exact .inr ⟨0,a₀⟩
      · exact .inr ⟨1,a₁⟩
      · exact .inr ⟨2,a₂⟩
      · exact .inr ⟨3,a₃⟩
    · rintro (al|⟨j,h⟩)
      · exact .inl (.inl al)
      refine Fin.cases (fun e => .inl (.inr (.inl e)))
        (Fin.cases (fun e => .inl (.inr (.inr e)))
          (Fin.cases (fun e => .inr (.inl e))
            (Fin.cases (fun e => .inr (.inr e)) (fun k => k.elim0)))) j h
  have eqv a x : GhSeedNameRead (M := M) L H q₀ q₁ q₂ q₃ v₀ v₁ v₂ v₃ a x ↔
      (M.mem a L ∧ Rd_entry_d a x H) ∨ ∃ j, a = q j ∧ x = vals j := by
    constructor
    · rintro (ax|ax|ax|ax|ax)
      · exact .inl ax
      · exact .inr ⟨0,ax⟩
      · exact .inr ⟨1,ax⟩
      · exact .inr ⟨2,ax⟩
      · exact .inr ⟨3,ax⟩
    · rintro (ax|⟨j,ax⟩)
      · exact .inl ax
      refine Fin.cases (fun k => .inr (.inl k))
        (Fin.cases (fun k => .inr (.inr (.inl k)))
          (Fin.cases (fun k => .inr (.inr (.inr (.inl k))))
            (Fin.cases (fun k => .inr (.inr (.inr (.inr k)))) (fun n => n.elim0)))) j ax
  have read₀ a x (ax : Rd_entry_d a x H) := (eqv a x).mpr (.inl ⟨hf.input_mem_of_pairMember ax,ax⟩)
  have read₁ j := (eqv (q j) (vals j)).mpr (.inr ⟨j,rfl,rfl⟩)
  have unique a x y
      (ax : GhSeedNameRead (M := M) L H q₀ q₁ q₂ q₃ v₀ v₁ v₂ v₃ a x)
      (ay : GhSeedNameRead (M := M) L H q₀ q₁ q₂ q₃ v₀ v₁ v₂ v₃ a y) : x = y := by
    rcases (eqv a x).mp ax with ⟨_,ax'⟩|⟨j,aj,rfl⟩
    · rcases (eqv a y).mp ay with ⟨_,ay'⟩|⟨k,ak,rfl⟩
      · exact hf.1.2 a x y ax' ay'
      · exact matchOld a x k ax' ak
    · rcases (eqv a y).mp ay with ⟨_,ay'⟩|⟨k,ak,rfl⟩
      · exact (matchOld a y j ay' aj).symm
      · exact matchNew j k (aj.symm.trans ak)
  obtainₛ (via [unique]) H',hf',read := ⟪a ∈ L₂ ↦ x ∈ W |
    GhSeedNameRead(L,H,q₀,q₁,q₂,q₃,v₀,v₁,v₂,v₃,a,x)⟫ using J
  case total =>
    intro a al
    rcases (domain a).mp al with al|⟨j,rfl⟩
    · obtain ⟨x,_,ax⟩ := hf.2.2 a al
      exact ⟨x,read₀ a x ax⟩
    · exact ⟨vals j,read₁ j⟩
  case bound =>
    intro a v _ av
    apply (shape v).mpr
    rcases (eqv a v).mp av with ⟨_,h⟩|k
    · exact .inl (hf.output_mem_of_pairMember h)
    · obtain ⟨j,_,eq⟩ := k
      exact .inr ⟨j,eq⟩
  have ret a x (ax : Rd_entry_d a x H) : Rd_entry_d a x H' :=
    (read a x).mpr ⟨(domain a).mpr (.inl (hf.input_mem_of_pairMember ax)),read₀ a x ax⟩
  have named j : Rd_entry_d (q j) (vals j) H' :=
    (read _ _).mpr ⟨(domain _).mpr (.inr ⟨j,rfl⟩),read₁ j⟩
  have ho' : M.IsSetSurjectiveOnto J H' L₂ W := by
    intro v vw
    rcases (shape v).mp vw with vu|⟨j,rfl⟩
    · obtain ⟨a,al,av⟩ := hs v vu
      exact ⟨a,(domain a).mpr (.inl al),ret a v av⟩
    · exact ⟨q j,(domain _).mpr (.inr ⟨j,rfl⟩),named j⟩
  have l2r : M.MemberSubset L₂ R := by
    intro a al
    rcases (domain a).mp al with al|⟨j,rfl⟩
    · exact (lr a al).1
    · exact qr j
  have outside {p a} (pr : M.mem p R) (pa : GhCodePair w f g p s a) : ¬ M.mem a L₂ := by
    intro al
    have oldNo (al : M.mem a L) : False := by
      rcases (lr a al).2 with ⟨b,br,h⟩|⟨b,br,h⟩
      · exact snf (gh_codePair_inj Z idx (rf _ pr) sf (rf _ br) idx.fst pa h).2
      · exact sng (gh_codePair_inj Z idx (rf _ pr) sf (rf _ br) idx.snd pa h).2
    rcases (domain a).mp al with al|⟨j,rfl⟩
    · exact oldNo al
    by_cases vu : M.mem (vals j) U
    · exact oldNo (old j vu).1
    · obtain ⟨_,b,br,_,h⟩ := new j vu
      exact snt (gh_codePair_inj Z idx (rf _ pr) sf (rf _ br) tf pa h).2
  obtain ⟨F,ff,fo,up,only⟩ := gh_dispatch_exclusive_map Z real idx l2r sf outside wv dv dw hf' ho' gf gs
  have back a v (av : Rd_entry_d a v F) (vu : M.mem v U) : M.mem a L := by
    have al := (only a v av).mpr ((shape v).mpr (.inl vu))
    rcases (domain a).mp al with al'|⟨j,rfl⟩
    · exact al'
    · have eq := ff.1.2 (q j) _ _ av (up _ _ (named j))
      exact (old j (eq ▸ vu)).1
  refine ⟨F,ff,fo,fun a v h => up a v (ret a v h),back,q,qr,fun j => up _ _ (named j),?_⟩
  intro a j av
  exact (domain a).mp ((only a _ av).mpr ((shape _).mpr (.inr ⟨j,rfl⟩)))

#print axioms gh_dispatch_exclusive_map
#print axioms gh_seed_exclusive_names
end UltimateL.Intro.RankMarker
