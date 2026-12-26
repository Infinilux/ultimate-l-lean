import ColumnZhuFactorTraceCertificate
import ColumnZhuCountableCover
import ColumnFactorOmegaAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

include ZE in
theorem zhu_factor_omega_alignment (e : FullMap M E)
    {w R X P L f D : M.Domain} {H Q h B W : E.Domain}
    (real : Baire_d J w R) (ow : M.IsOrdinal w)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (countable:∀ f p,E.mem (e.map p) H →
      (∀ x,M.mem x p→∃n,M.mem n w∧Rd_entry_d x n f) →
      ∃n,M.mem n w∧∃q,E.mem (e.map q) H∧∀x,M.mem x q→Rd_entry_d x n f)
    (read : FactorCollapseRead e X H Q h B)
    (wf : FactorValue e Q h f W) (cw : FactorConst (M:=M) R w f)
    (df : M.IsSetFunctionFromTo J D w X)
    (dconst : ∀ n g,Rd_entry_d n g D → FactorConst (M:=M) R n g) :
    W=e.map w ∧ ∀ n g,Rd_entry_d n g D → FactorValue e Q h g (e.map n) := by
  have sub p (pg : E.mem (e.map p) H) := pc.sub p (gen.proper p pg).1
  have cmp {n g a} (ng : Rd_entry_d n g D) (ga : FactorValue e Q h g a) :
      E.mem a W := (zhu_factor_constants_compare Z e real pc gen read ga wf (dconst n g ng) cw).2.mpr (df.input_mem_of_pairMember ng)
  have onto a (aW : E.mem a W) :
      ∃ n,M.mem n w ∧ ∃ g,Rd_entry_d n g D ∧ FactorValue e Q h g a := by
    obtain ⟨g,gX,ga⟩ := read.onto a (read.trans W (read.bounds f W wf).2 a aW)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read ga wf cw sub).mp aW
    obtain ⟨n,nw,q,qg,hn⟩ := countable g p pg
      (fun x xp=>by obtain ⟨v,xv,vw⟩ := hit x xp; exact ⟨v,vw,xv⟩)
    obtain ⟨k,kX,nk⟩ := df.2.2 n nw
    obtain ⟨b,bB,kb⟩ := read.total k kX
    have ab := (factor_equal_const Z e read ga kb (dconst n k nk) sub).mpr ⟨q,qg,hn⟩
    exact ⟨n,nw,k,nk,ab.symm ▸ kb⟩
  have tr : E.TransitiveSet W := by
    intro a aW b ba
    obtain ⟨n,nw,k,nk,ka⟩ := onto a aW
    obtain ⟨g,gX,gb⟩ := read.onto b (read.trans a (read.bounds k a ka).2 b ba)
    obtain ⟨p,pg,hit⟩ := (factor_member_const Z e read gb ka (dconst n k nk) sub).mp ba
    exact (factor_member_const Z e read gb wf cw sub).mpr ⟨p,pg,fun x xp=>by
      obtain ⟨v,xv,vn⟩ := hit x xp
      exact ⟨v,xv,ow.transitive n nw v vn⟩⟩
  let ew := e.map w
  let eD := e.map D
  have ent n g : Rd_entry_d n g D ↔ Rd_entry_d (e.map n) (e.map g) eD :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 n g D
  have edf := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full df
  obtainₛ (point) C,cf,cr := ⟪n ∈ ew ↦ a ∈ W | ∃ g t,rd_entry0_sat_l(n,g,eD) ∧ rd_entry0_sat_l(g,t,Q) ∧ rd_entry0_sat_l(t,a,h)⟫ using JE
  case value =>
    intro n nw
    obtain ⟨n₀,nw₀,en⟩ := (e.full w n).mp nw
    subst n
    obtain ⟨g,gX,ng⟩ := df.2.2 n₀ nw₀
    obtain ⟨a,aB,ga⟩ := read.total g gX
    refine ⟨a,cmp ng ga,?_,?_⟩
    · obtain ⟨t,gt,ta⟩ := ga
      exact ⟨e.map g,t,(ent n₀ g).mp ng,gt,ta⟩
    · rintro b ⟨g',t',ng',gt',tb⟩
      have eq := edf.1.2 _ (e.map g) g' ((ent n₀ g).mp ng) ng'
      subst g'
      exact (read.eq_read g g a b ga ⟨t',gt',tb⟩).mpr (by
        obtain ⟨p,pg⟩ := gen.inhabited
        exact ⟨p,pg,fun x xp=>⟨n₀,(factor_const_read Z (dconst n₀ g ng) x n₀).mpr ⟨sub p pg x xp,rfl⟩,
          (factor_const_read Z (dconst n₀ g ng) x n₀).mpr ⟨sub p pg x xp,rfl⟩⟩⟩)
  have graph n g a (ng : Rd_entry_d n g D) (ga : FactorValue e Q h g a) :
      Rd_entry_d (e.map n) a C := by
    obtain ⟨t,gt,ta⟩ := ga
    exact (cr _ _).mpr ⟨e.mem.mpr (df.input_mem_of_pairMember ng),e.map g,t,(ent n g).mp ng,gt,ta⟩
  have con : ∀ a,E.mem a W → ∃ n,E.mem n ew ∧ Rd_entry_d n a C := by
    intro a aW
    obtain ⟨n,nw,g,ng,ga⟩ := onto a aW
    exact ⟨e.map n,e.mem.mpr nw,graph n g a ng ga⟩
  have orderC n m a b (na : Rd_entry_d n a C) (mb : Rd_entry_d m b C) :
      E.mem a b ↔ E.mem n m := by
    obtain ⟨n₀,nw,rfl⟩ := (e.full w n).mp (cf.input_mem_of_pairMember na)
    obtain ⟨m₀,mw,rfl⟩ := (e.full w m).mp (cf.input_mem_of_pairMember mb)
    obtain ⟨g,gX,ng⟩ := df.2.2 n₀ nw
    obtain ⟨k,kX,mk⟩ := df.2.2 m₀ mw
    obtain ⟨a',_,ga⟩ := read.total g gX
    obtain ⟨b',_,kb⟩ := read.total k kX
    have aa := cf.1.2 _ _ _ na (graph n₀ g a' ng ga)
    have bb := cf.1.2 _ _ _ mb (graph m₀ k b' mk kb)
    subst a; subst b
    exact (zhu_factor_constants_compare Z e real pc gen read ga kb (dconst n₀ g ng) (dconst m₀ k mk)).2.trans e.mem.symm
  obtainₛ Trel,_rel,rr := ⟪n,m ∈ ew | n ∈ m⟫ using JE
  obtainₛ (point) I,ifn,ir := ⟪n ∈ ew ↦ m ∈ ew | m=n⟫ using JE
  have ewt : E.TransitiveSet ew := (image_ordinal_l e.map e.inj e.full Z.1
    (fun _ => KP.mem_minimal_exists_d KE) ow).transitive
  have one : Wc_map_d ew Trel W C := ⟨tr,fn0_of_function_l KE cf,con,fun n nw a aW na b bW=>by
    constructor
    · intro ba
      obtain ⟨m,mw,mb⟩ := con b bW
      exact ⟨m,mw,(rr m n).mpr ⟨mw,nw,(orderC m n b a mb na).mp ba⟩,mb⟩
    · rintro ⟨m,mw,mn,mb⟩
      exact (orderC m n b a mb na).mpr ((rr m n).mp mn).2.2⟩
  have two : Wc_map_d ew Trel ew I := ⟨ewt,fn0_of_function_l KE ifn,
    fun a aw=>⟨a,aw,(ir a a).mpr ⟨aw,rfl⟩⟩,fun n nw a aw na b bw=>by
    have eq := ((ir n a).mp na).2
    subst a
    exact ⟨fun bn=>⟨b,bw,(rr b n).mpr ⟨bw,nw,bn⟩,(ir b b).mpr ⟨bw,rfl⟩⟩,
      fun ⟨m,mw,mn,mb⟩=>((ir m b).mp mb).2.symm ▸ ((rr m n).mp mn).2.2⟩⟩
  refine ⟨one.unique_l ZE two,?_⟩
  have CI := one.graph_unique_l ZE two
  intro n g ng
  obtain ⟨a,aB,ga⟩ := read.total g (df.output_mem_of_pairMember ng)
  have ea : a=e.map n := ((ir _ _).mp (CI ▸ graph n g a ng ga)).2
  exact ea ▸ ga
#print axioms zhu_factor_omega_alignment
end UltimateL.RouteCol
