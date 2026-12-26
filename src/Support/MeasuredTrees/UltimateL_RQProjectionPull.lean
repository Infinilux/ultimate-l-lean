import UltimateL_RQRealProjection
import UltimateL_Intro_TailColor
import UltimateL_Intro_Inclusion

/-! # A projected relation descends through a full map covering the reals -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M D : Structure.{u}} (Z : M.Models ZF) (ZD : D.Models ZF) (e : FullMap M D)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)
variable {w R J B x y r : M.Domain}

theorem mapped_digits (digits : Npair_d I w J) : Npair_d ID (e.map w) (e.map J) := by
  obtain ⟨W,prod,bij⟩ := digits
  exact ⟨e.map W,image_product_l (hEN := ZD.1) (hPN := KP.exists_pair (ZF.modelsKP ZD))
    e.map e.inj e.full prod,
    KP.kp_bijection_image_l (ZF.modelsKP Z) (ZF.modelsKP ZD) e.map e.inj e.full bij⟩

/-- Pairing commutes with e for the whole internal sequence, including
coordinates outside the standard cut. -/
theorem pair_real_image (digits : Npair_d I w J)
    (fx : M.IsSetFunctionFromTo I x w w) (fy : M.IsSetFunctionFromTo I y w w)
    (rp : Rp_d I J x y r) : Rp_d ID (e.map J) (e.map x) (e.map y) (e.map r) := by
  have map := fe_fn_image_l Z.1 ZD.1 e.map e.inj e.full
  have lift {z} (f : M.IsSetFunctionFromTo I z w w) :=
    fn0_function_l (ZF.modelsKP ZD) ((map _ _ _).mp (fn0_of_function_l (ZF.modelsKP Z) f))
  have fr := rp_type_l I Z digits fx fy rp
  have er := lift fr
  obtain ⟨t,ft,rt⟩ := rp_exists_l ID ZD (mapped_digits Z ZD e digits) (lift fx) (lift fy)
  have equal (i : D.Domain) (hi : D.mem i (e.map w)) :
      ∃ v, D.PairMember ID i v (e.map r) ∧ D.PairMember ID i v t := by
    obtain ⟨k,hk,rfl⟩ := (e.full _ _).mp hi
    obtain ⟨z,_,kz⟩ := fr.2.2 k hk
    obtain ⟨a,b,ka,kb,p,ab,pz⟩ := (rp.2 k z).mp kz
    exact ⟨e.map z,mapped_edge e kz,(rt.2 _ _).mpr ⟨e.map a,e.map b,mapped_edge e ka,
      mapped_edge e kb,e.map p,image_kpair_l e.map e.full ab,mapped_edge e pz⟩⟩
  have eq : e.map r = t := by
    apply er.1.1.eq_of_pairMember_iff ZD.1 ft.1.1
    intro i v
    constructor
    · intro iv
      obtain ⟨z,iz,jz⟩ := equal i (er.input_mem_of_pairMember iv)
      exact er.1.2 i z v iz iv ▸ jz
    · intro iv
      obtain ⟨z,iz,jz⟩ := equal i (ft.input_mem_of_pairMember iv)
      exact ft.1.2 i z v jz iv ▸ iz
  exact eq.symm ▸ rt

/-- Separation is performed inside the smaller model. The witness y
comes back because the real space is the full image of R. -/
theorem pull_real_projection (real : Baire_d I w R) (digits : Npair_d I w J)
    {A : D.Domain} (sub : D.MemberSubset A (e.map R))
    (pr : RealProjection ZD (e.map R) (e.map J) (e.map B) A) :
    ∃ A₀, e.map A₀ = A ∧ M.MemberSubset A₀ R ∧ RealProjection Z R J B A₀ := by
  obtainₛ A₀,law := ⟪x ∈ R | ∃ y ∈ R, ∃ r ∈ B, Rp_d(J,x,y,r)⟫ using I
  have same (x : M.Domain) (hx : M.mem x R) : M.mem x A₀ ↔ D.mem (e.map x) A := by
    rw [law x,pr _ (e.mem.mpr hx)]
    have xx := (real.2 x).mp hx
    constructor
    · rintro ⟨_,y,hy,r,hr,h⟩
      exact ⟨e.map y,e.map r,e.mem.mpr hy,e.mem.mpr hr,
        pair_real_image Z ZD e digits xx ((real.2 y).mp hy) h⟩
    · rintro ⟨y,r,hy,hr,h⟩
      obtain ⟨y₀,hy₀,rfl⟩ := (e.full R y).mp hy
      have yy := (real.2 y₀).mp hy₀
      obtain ⟨r₀,_,h₀⟩ := rp_exists_l I Z digits xx yy
      have eq := rp_unique_l ID ZD.1 h (pair_real_image Z ZD e digits xx yy h₀)
      exact ⟨hx,y₀,hy₀,r₀,e.mem.mp (eq ▸ hr),h₀⟩
  have sub₀ : M.MemberSubset A₀ R := fun x h => ((law x).mp h).1
  refine ⟨A₀,?_,sub₀,?_⟩
  · apply ZD.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp hz
      exact (same x (sub₀ x hx)).mp hx
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp (sub _ hz)
      exact e.mem.mpr ((same x hx).mpr hz)
  · intro x hx
    rw [law x]
    exact ⟨fun ⟨_,y,hy,r,hr,h⟩ => ⟨y,r,hy,hr,h⟩,fun ⟨y,r,hy,hr,h⟩ => ⟨hx,y,hy,r,hr,h⟩⟩


/-- A subset of an internally countable set is recovered by its
characteristic real. No fullness on arbitrary power sets is used. -/
theorem pull_countable_subset (real : Baire_d I w R)
    (re : Baire_d ID (e.map w) (e.map R)) {W : M.Domain}
    (count : M.CardinalLessOrEqual I W w) {L : D.Domain}
    (sub : D.MemberSubset L (e.map W)) : ∃ l, e.map l = L := by
  obtain ⟨f,inj⟩ := count
  obtain ⟨d,_,dw⟩ := real.1.1.1
  obtain ⟨a,succ,aw⟩ := real.1.1.2 d dw
  have ne : e.map d ≠ e.map a := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) d
    ((e.inj h).symm ▸ succ.predecessor_mem)
  let g := e.map f
  let v := e.map w
  obtainₛ X,law := ⟪i ∈ v | ∃ s ∈ L, rd_entry0_sat_l(s,i,g)⟫
  obtain ⟨r,code⟩ := Category.char_exists ZD (e.mem.mpr dw) (e.mem.mpr aw) X
  obtain ⟨r₀,_,rfl⟩ := (e.full R r).mp ((re.2 r).mpr (fn0_function_l (ZF.modelsKP ZD) code.1))
  obtainₛ l,mem := ⟪s ∈ W | ∃ i, rd_entry0_sat_l(s,i,f) ∧ rd_entry0_sat_l(i,d,r₀)⟫
  have compare s (sw : M.mem s W) : M.mem s l ↔ D.mem (e.map s) L := by
    obtain ⟨i,iw,si⟩ := inj.1.2.2 s sw
    have digit : Rd_entry_d i d r₀ ↔ D.mem (e.map i) X :=
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1 _ _ _).trans
        (code.digit ne (e.mem.mpr iw))
    constructor
    · intro h
      obtain ⟨_,j,sj,jd⟩ := (mem s).mp h
      have eqj := inj.1.1.2 _ _ _ sj si
      subst j
      obtain ⟨_,t,tl,ti⟩ := (law _).mp (digit.mp jd)
      obtain ⟨t₀,_,rfl⟩ := (e.full W t).mp (sub t tl)
      have ti₀ := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z))
        ZD.1 t₀ _ f).mpr ti
      exact inj.2 _ _ _ ti₀ si ▸ tl
    · intro h
      exact (mem s).mpr ⟨sw,i,si,digit.mpr ((law _).mpr ⟨e.mem.mpr iw,_,h,mapped_edge e si⟩)⟩
  refine ⟨l,ZD.1.eq_of_same_members _ _ fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨s,sl,rfl⟩ := (e.full _ _).mp h
    exact (compare s ((mem s).mp sl).1).mp sl
  · intro h
    obtain ⟨s,sw,rfl⟩ := (e.full _ _).mp (sub _ h)
    exact e.mem.mpr ((compare s sw).mpr h)

theorem pull_closed_projection (real : Baire_d I w R)
    (re : Baire_d ID (e.map w) (e.map R)) (digits : Npair_d I w J)
    {A : D.Domain} (sub : D.MemberSubset A (e.map R))
    (pr : ClosedProjection ZD (e.map w) (e.map R) (e.map J) (e.map B) A) :
    ∃ A₀, e.map A₀ = A ∧ M.MemberSubset A₀ R ∧ ClosedProjection Z w R J B A₀ := by
  obtain ⟨W,L,D₀,ws,lw,sr,keep,proj⟩ := pr
  obtain ⟨w₀,space⟩ := ZF.fseq_space_exists_l I Z real.1 w
  have space' := image_fseq_l Z ZD e.map e.inj e.full real.1 re.1 space
  obtain rfl := ZD.1.eq_of_same_members W (e.map w₀) fun x => (ws x).trans (space' x).symm
  obtainₛ f,idf := ⟪idₛ(w)⟫ using I
  have count := ZF.countable_fseq_l I Z real.1 ⟨f,idf.1⟩ space
  obtain ⟨l,rfl⟩ := pull_countable_subset Z ZD e real re count lw
  have branches x : Branch_d w₀ l x ↔ Branch_d (e.map w₀) (e.map l) (e.map x) := by
    constructor
    · intro h t tw tx
      obtain ⟨s,sw,rfl⟩ := (e.full _ _).mp tw
      exact e.mem.mpr (h _ sw ((image_subset_iff_l e.map e.inj e.full).mp tx))
    · intro h s sw sx
      exact e.mem.mp (h _ (e.mem.mpr sw) (mapped_sub e sx))
  obtainₛ b,mem := ⟪x ∈ R | Branch_d(w₀,l,x) ∧ x ∈ B⟫
  have exactB x (hx : M.mem x R) := (mem x).trans (and_iff_right hx)
  have eq : e.map b = D₀ := by
    apply ZD.1.eq_of_same_members
    intro y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := (e.full b y).mp h
      obtain ⟨xr,br,xb⟩ := (mem x).mp hx
      exact (keep _ (e.mem.mpr xr)).mpr ⟨(branches x).mp br,e.mem.mpr xb⟩
    · intro h
      obtain ⟨x,xr,rfl⟩ := (e.full R y).mp (sr _ h)
      obtain ⟨br,xb⟩ := (keep _ (e.mem.mpr xr)).mp h
      exact e.mem.mpr ((exactB x xr).mpr ⟨(branches x).mpr br,e.mem.mp xb⟩)
  rw [← eq] at proj
  obtain ⟨A₀,ea,sa,pa⟩ := pull_real_projection Z ZD e real digits sub proj
  exact ⟨A₀,ea,sa,w₀,l,b,space,(image_subset_iff_l e.map e.inj e.full).mp lw,
    fun x hx => ((mem x).mp hx).1,exactB,pa⟩

end UltimateL.Sealing.Measure
