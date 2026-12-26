import ColumnEnumBits
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M Q : Structure.{0}} (Z : M.Models ZF) (V : Q.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP V
local_alias "I" => kp_pair_l K

set_predicate CodedDigit / codedDigit_m (w z h i j n) in Q using V,I :=
  ⟪∃ k ∈ w,NatTriple(i,j,n,k) ∧ ∃ a,rd_entry0_sat_l(k,a,h) ∧ PrefixTestHit(z,a)⟫
set_predicate CodedRow / codedRow_m (w z h i y) in Q using V,I :=
  ⟪∀ j ∈ w,∀ n ∈ w,rd_entry0_sat_l(j,n,y) ↔ CodedDigit(w,z,h,i,j,n)⟫

include Z V in
theorem recover_enum_from_branch (e : FullMap Q M)
    {w R z h : Q.Domain} {R' A b one g S : M.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) R')
    (gf : M.IsSetFunctionFromTo J g (e.map w) R')
    (hf : M.IsSetFunctionFromTo J (e.map h) (e.map w) S)
    (split : ∀ a,M.mem a S → (M.mem a A ↔ PrefixTestHit (M:=M) (e.map z) a))
    (fit : BitFit (M:=M) A b one (e.map h))
    (bits : ∀ i j n k,M.mem i (e.map w) → M.mem j (e.map w) → M.mem n (e.map w) →
      NatTriple Z i j n k → (Rd_entry_d k one b ↔ ∃ y,Rd_entry_d i y g ∧ Rd_entry_d j n y)) :
    ∃ f,Q.IsSetFunctionFromTo I f w R ∧ e.map f=g := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1
  have triple {i j n k : Q.Domain} (h : NatTriple V i j n k) : NatTriple Z (e.map i) (e.map j) (e.map n) (e.map k) := by
    obtain ⟨l,ij,ln⟩ := h
    exact ⟨e.map l,oc_pair_image_l V Z e.map e.inj e.full ij,oc_pair_image_l V Z e.map e.inj e.full ln⟩
  have uniq {i j n k k' : M.Domain} (t : NatTriple Z i j n k) (u : NatTriple Z i j n k') : k=k' := by
    obtain ⟨l,ij,ln⟩ := t
    obtain ⟨l',ij',ln'⟩ := u
    have eq := oc_pair_unique_l J Z ij ij'
    subst l'
    exact oc_pair_unique_l J Z ln ln'
  have tp {a : Q.Domain} : PrefixTestHit (M:=Q) z a ↔ PrefixTestHit (M:=M) (e.map z) (e.map a) := by
    constructor
    · rintro ⟨t,ta,tz⟩
      exact ⟨e.map t,e.mem.mpr ta,(image_subset_iff_l e.map e.inj e.full).mpr tz⟩
    · rintro ⟨t,ta,tz⟩
      obtain ⟨s,sa,rfl⟩ := (e.full a t).mp ta
      exact ⟨s,sa,(image_subset_iff_l e.map e.inj e.full).mp tz⟩
  have read i j n (iw : Q.mem i w) (jw : Q.mem j w) (nw : Q.mem n w) :
      CodedDigit V w z h i j n ↔ ∃ y,Rd_entry_d (e.map i) y g ∧ Rd_entry_d (e.map j) (e.map n) y := by
    constructor
    · rintro ⟨k,kw,t,a,ka,za⟩
      have ka' := (ent k a h).mp ka
      exact (bits _ _ _ _ (e.mem.mpr iw) (e.mem.mpr jw) (e.mem.mpr nw) (triple t)).mp
        ((fit _ _ ka').mp ((split _ (hf.output_mem_of_pairMember ka')).mpr (tp.mp za)))
    · intro rhs
      obtain ⟨k,kw,t⟩ := nat_triple_exists V real.1 iw jw nw
      obtain ⟨a,aS,ka⟩ := hf.2.2 (e.map k) (e.mem.mpr kw)
      have za := (split a aS).mp ((fit _ _ ka).mpr ((bits _ _ _ _ (e.mem.mpr iw) (e.mem.mpr jw) (e.mem.mpr nw) (triple t)).mpr rhs))
      obtain ⟨k',a',ka',ke,ae⟩ := image_entry_pull_l K Z.1 e.map e.inj e.full ka
      have eq := e.inj ke
      subst k'
      exact ⟨k,kw,t,a',ka',tp.mpr (ae.symm ▸ za)⟩
  have row i (iw : Q.mem i w) : ∃ y,Q.mem y R ∧ CodedRow V w z h i y ∧ ∀ x,Rd_entry_d (e.map i) x g → x=e.map y := by
    obtain ⟨x,xR,ix⟩ := gf.2.2 (e.map i) (e.mem.mpr iw)
    have xf := (real'.2 x).mp xR
    obtainₛ (point) y,yf,yr := ⟪j ∈ w ↦ n ∈ w | n ∈ w ∧ CodedDigit(w,z,h,i,j,n)⟫ using I
    case total =>
      intro j jw
      obtain ⟨p,pw,jp⟩ := xf.2.2 (e.map j) (e.mem.mpr jw)
      obtain ⟨n,nw,rfl⟩ := (e.full w p).mp pw
      exact ⟨n,nw,(read i j n iw jw nw).mpr ⟨x,ix,jp⟩⟩
    case unique =>
      intro j jw n m nd md
      obtain ⟨a,ia,ja⟩ := (read i j n iw jw nd.1).mp nd.2
      obtain ⟨c,ic,jc⟩ := (read i j m iw jw md.1).mp md.2
      have eq := gf.1.2 _ _ _ ia ix
      subst a
      have eq := gf.1.2 _ _ _ ic ix
      subst c
      exact e.inj (xf.1.2 _ _ _ ja jc)
    have yy : CodedRow V w z h i y := fun j jw n nw=>(yr j n).trans ⟨fun a=>a.2.2,fun a=>⟨jw,nw,a⟩⟩
    have yimage := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full yf
    have eq : x=e.map y := by
      apply xf.1.1.eq_of_pairMember_iff Z.1 yimage.1.1
      intro a p
      constructor
      · intro ap
        obtain ⟨j,jw,rfl⟩ := (e.full w a).mp (xf.input_mem_of_pairMember ap)
        obtain ⟨n,nw,rfl⟩ := (e.full w p).mp (xf.output_mem_of_pairMember ap)
        exact (ent ..).mp ((yy j jw n nw).mpr ((read i j n iw jw nw).mpr ⟨x,ix,ap⟩))
      · intro ap
        obtain ⟨j,jw,rfl⟩ := (e.full w a).mp (yimage.input_mem_of_pairMember ap)
        obtain ⟨n,nw,rfl⟩ := (e.full w p).mp (yimage.output_mem_of_pairMember ap)
        obtain ⟨a',ia,ja⟩ := (read i j n iw jw nw).mp ((yy j jw n nw).mp ((ent ..).mpr ap))
        exact gf.1.2 _ _ _ ia ix ▸ ja
    exact ⟨y,(real.2 y).mpr yf,yy,fun a ia=>(gf.1.2 _ _ _ ia ix).trans eq⟩
  obtainₛ (point) f,ff,fr := ⟪i ∈ w ↦ y ∈ R | y ∈ R ∧ CodedRow(w,z,h,i,y)⟫ using I
  case total =>
    intro i iw
    obtain ⟨y,yr,rr,eq⟩ := row i iw
    exact ⟨y,yr,rr⟩
  case unique =>
    intro i iw y u yr ur
    have rr := yr.2
    have a := (real.2 y).mp yr.1
    have b := (real.2 u).mp ur.1
    apply a.1.1.eq_of_pairMember_iff V.1 b.1.1
    intro j n
    exact ⟨fun jn=>(ur.2 j (a.input_mem_of_pairMember jn) n (a.output_mem_of_pairMember jn)).mpr
      ((rr j (a.input_mem_of_pairMember jn) n (a.output_mem_of_pairMember jn)).mp jn),
      fun jn=>(rr j (b.input_mem_of_pairMember jn) n (b.output_mem_of_pairMember jn)).mpr
      ((ur.2 j (b.input_mem_of_pairMember jn) n (b.output_mem_of_pairMember jn)).mp jn)⟩
  refine ⟨f,ff,?_⟩
  have fi := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full ff
  apply fi.1.1.eq_of_pairMember_iff Z.1 gf.1.1
  intro i x
  -- both functions have the same row iff; reconstruct via row in Q
  constructor
  · intro ix
    obtain ⟨a,aw,rfl⟩ := (e.full w i).mp (fi.input_mem_of_pairMember ix)
    obtain ⟨y,yr,rr,eq⟩ := row a aw
    have ay := (fr a y).mpr ⟨aw,yr,rr⟩
    obtain ⟨u,uR,au⟩ := gf.2.2 (e.map a) (e.mem.mpr aw)
    exact ((eq u au).trans (fi.1.2 _ _ _ ((ent ..).mp ay) ix)) ▸ au
  · intro ix
    obtain ⟨a,aw,rfl⟩ := (e.full w i).mp (gf.input_mem_of_pairMember ix)
    obtain ⟨y,yr,rr,eq⟩ := row a aw
    have ay := (fr a y).mpr ⟨aw,yr,rr⟩
    exact (eq x ix).symm ▸ (ent ..).mp ay

#print axioms recover_enum_from_branch
end UltimateL.RouteCol
