import ColumnWellorderedCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate BitCode / bitCode_m (w P f o s A c) in M :=
  ⟪∀ i ∈ w, ∀ n ∈ w, rd_entry0_sat_l(i,n,c) ↔
    ∃ p ∈ P, rd_entry0_sat_l(i,p,f) ∧ ((p ∈ A ∧ GhEqual(n,s)) ∨ (p ∉ A ∧ GhEqual(n,o)))⟫

theorem subset_code_exists {w R P f o s A : M.Domain}
    (real : Baire_d J w R) (fn : M.IsSetFunctionFromTo J f w P)
    (ow : M.mem o w) (sw : M.mem s w) :
    ∃ c,M.mem c R ∧ BitCode w P f o s A c := by
  obtainₛ (point) c,cf,read := ⟪i ∈ w ↦ n ∈ w |
    ∃ p ∈ P, rd_entry0_sat_l(i,p,f) ∧ ((p ∈ A ∧ GhEqual(n,s)) ∨ (p ∉ A ∧ GhEqual(n,o)))⟫ using J
  case value =>
    intro i iw
    obtain ⟨p,pp,ip⟩ := fn.2.2 i iw
    by_cases pa : M.mem p A
    · refine ⟨s,sw,⟨p,pp,ip,.inl ⟨pa,rfl⟩⟩,?_⟩
      rintro n ⟨q,qp,iq,hit⟩
      obtain rfl := fn.1.2 i p q ip iq
      exact hit.elim (fun h=>h.2.symm) (fun h=>(h.1 pa).elim)
    · refine ⟨o,ow,⟨p,pp,ip,.inr ⟨pa,rfl⟩⟩,?_⟩
      rintro n ⟨q,qp,iq,hit⟩
      obtain rfl := fn.1.2 i p q ip iq
      exact hit.elim (fun h=>(pa h.1).elim) (fun h=>h.2.symm)
  exact ⟨c,(real.2 c).mpr cf,fun i iw n _=>(read i n).trans (and_iff_right iw)⟩

theorem bit_code_unique {w R P f o s A c d : M.Domain}
    (real : Baire_d J w R) (cr : M.mem c R) (dr : M.mem d R)
    (a : BitCode w P f o s A c) (b : BitCode w P f o s A d) : c=d := by
  apply (fn0_of_function_l K ((real.2 c).mp cr)).ext_l Z.1 (fn0_of_function_l K ((real.2 d).mp dr))
  intro i iw
  obtain ⟨v,vw,iv⟩ := ((real.2 c).mp cr).2.2 i iw
  exact ⟨v,iv,(b i iw v vw).mpr ((a i iw v vw).mp iv)⟩

theorem bit_code_injective {w R P f o s A B c : M.Domain}
    (_real : Baire_d J w R) (_cr : M.mem c R)
    (fn : M.IsSetFunctionFromTo J f w P) (onto : M.IsSetSurjectiveOnto J f w P)
    (sw : M.mem s w) (ne : s≠o) (as : M.MemberSubset A P) (bs : M.MemberSubset B P)
    (a : BitCode w P f o s A c) (b : BitCode w P f o s B c) : A=B := by
  apply Z.1.eq_of_same_members A B
  intro p
  have get (pp : M.mem p P) : M.mem p A ↔ M.mem p B := by
    obtain ⟨i,iw,ip⟩ := onto p pp
    have eq DA (code : BitCode w P f o s DA c) : M.mem p DA ↔ Rd_entry_d i s c := by
      constructor
      · intro pa; exact (code i iw s sw).mpr ⟨p,pp,ip,.inl ⟨pa,rfl⟩⟩
      · intro hit
        obtain ⟨q,_,iq,ans⟩ := (code i iw s sw).mp hit
        obtain rfl := fn.1.2 i p q ip iq
        exact ans.elim (fun h=>h.1) (fun h=>(ne h.2).elim)
    exact (eq A a).trans (eq B b).symm
  exact ⟨fun pa=>(get (as p pa)).mp pa,fun pb=>(get (bs p pb)).mpr pb⟩

/-- In AD+DC, a nonempty ordinal-enumerated set of subsets of a
countable set is countable. The actual power set of the small constructible
ground will be such a set, not the ambient full power set. -/
theorem ordinal_enumerated_subsets_countable {w R P F B α q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (fn : M.IsSetFunctionFromTo J F w P) (onto : M.IsSetSurjectiveOnto J F w P)
    (ord : M.IsOrdinal α) (qf : M.IsSetFunctionFromTo J q α B) (qo : M.IsSetSurjectiveOnto J q α B)
    (sub : ∀ X,M.mem X B → M.MemberSubset X P)
    (inh : ∃ X,M.mem X B) :
    ∃ G,Fn0_d w B G ∧ M.IsSetSurjectiveOnto J G w B := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨s,ss,sw⟩ := real.1.1.2 o ow
  have ne : s≠o := fun eq=>oe o (eq ▸ ss.predecessor_mem)
  obtainₛ A,ar := ⟪c ∈ R | ∃ X ∈ B, BitCode(w,P,F,o,s,X,c)⟫
  obtainₛ (point) H,hf,hr := ⟪k ∈ α ↦ c ∈ A | c ∈ A ∧ ∃ X ∈ B,
      rd_entry0_sat_l(k,X,q) ∧ BitCode(w,P,F,o,s,X,c)⟫ using J
  case total =>
    intro k ka
    obtain ⟨X,xb,kx⟩ := qf.2.2 k ka
    obtain ⟨c,cr,code⟩ := subset_code_exists Z (A:=X) real fn ow sw
    exact ⟨c,(ar c).mpr ⟨cr,X,xb,code⟩,X,xb,kx,code⟩
  case unique =>
    rintro k _ c d ⟨ca,X,xb,kx,code⟩ ⟨da,Y,yb,ky,code'⟩
    obtain rfl := qf.1.2 k X Y kx ky
    exact bit_code_unique Z real ((ar c).mp ca).1 ((ar d).mp da).1 code code'
  have hs : M.IsSetSurjectiveOnto J H α A := by
    intro c ca
    obtain ⟨_,X,xb,code⟩ := (ar c).mp ca
    obtain ⟨k,ka,kx⟩ := qo X xb
    exact ⟨k,ka,(hr k c).mpr ⟨ka,ca,X,xb,kx,code⟩⟩
  obtain ⟨X,xb⟩ := inh
  obtain ⟨a,ar',ac⟩ := subset_code_exists Z (A:=X) real fn ow sw
  obtain ⟨g,gf,go⟩ := ordinal_enumerated_real_set_countable Z real ad dc
    (fun c ca=>((ar c).mp ca).1) ord hf hs ((ar a).mpr ⟨ar',X,xb,ac⟩)
  obtainₛ (point) G,GF,read := ⟪i ∈ w ↦ Y ∈ B | Y ∈ B ∧ ∃ c ∈ A,
      rd_entry0_sat_l(i,c,g) ∧ BitCode(w,P,F,o,s,Y,c)⟫ using J
  case total =>
    intro i iw
    obtain ⟨c,ca,ic⟩ := (fn0_function_l K gf).2.2 i iw
    obtain ⟨cr,Y,yb,code⟩ := (ar c).mp ca
    exact ⟨Y,yb,c,ca,ic,code⟩
  case unique =>
    rintro i _ Y Y' ⟨yb,c,ca,ic,code⟩ ⟨yb',d,da,id',code'⟩
    obtain rfl := (fn0_function_l K gf).1.2 i c d ic id'
    exact bit_code_injective Z real ((ar c).mp ca).1 fn onto sw ne (sub Y yb) (sub Y' yb') code code'
  refine ⟨G,fn0_of_function_l K GF,fun Y yb=>?_⟩
  obtain ⟨c,cr,code⟩ := subset_code_exists Z (A:=Y) real fn ow sw
  have ca := (ar c).mpr ⟨cr,Y,yb,code⟩
  obtain ⟨i,iw,ic⟩ := go c ca
  exact ⟨i,iw,(read i Y).mpr ⟨iw,yb,c,ca,ic,code⟩⟩
#print axioms ordinal_enumerated_subsets_countable
end UltimateL.RouteCol
